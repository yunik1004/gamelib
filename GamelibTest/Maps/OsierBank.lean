import Gamelib.Interaction.Buffer
import Gamelib.Interaction.ControlMode
import Gamelib.Interaction.Grasp
import Gamelib.Interaction.Menu.Flow
import Gamelib.Interaction.Menu.Screen
import Gamelib.Interaction.Tracking
import Gamelib.Simulation.CaseFile
import Gamelib.Simulation.Chatter
import Gamelib.Simulation.DayLife
import Gamelib.Simulation.StackBag
import Gamelib.Space.Placement
import Gamelib.Space.Viewpoint
import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.Village
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Production.Audit

/-!
# Osier Bank | A garden, a lake and six neighbors

The player takes over a garden at the edge of a lake village. The player grows crops, fishes, keeps hens, makes friends and repairs the five lamps of the
old causeway. A year has four seasons of 24 days. A week has six days.

Lengths are meters and money is shells. The time of the day is in game minutes after midnight, and one game minute takes 0.8 seconds. Days of the year count from zero.
The simulated players follow fixed rules. They are not people, and each rate holds for these rules and seeds only.
-/
set_option maxRecDepth 4000
namespace GamelibTest.OsierBank
open Gamelib Gamelib.DesignDoc Gamelib.Lab Blockout

/-- The first seed of all checks with chance. The tuning used other seeds. Change it to test each rate again. -/
def fresh : Nat := 1450000000

/-! ## Calendar and weather -/

inductive Sky where | dry | rain | snow deriving Repr, DecidableEq, Inhabited
/-- Snow waters nothing. -/
def year : Almanac Sky := {week := 6, seasons := [⟨"Thaw",24,[(.dry,65),(.rain,35)]⟩,⟨"High Sun",24,[(.dry,85),(.rain,15)]⟩,⟨"Amber",24,[(.dry,70),(.rain,30)]⟩,⟨"Frost",24,[(.dry,65),(.snow,35)]⟩]}
abbrev When := Almanac.When Sky
def wake : Nat := 360
def bedtime : Nat := 1440
def secondsPerMinute : Rat := 4/5
def dayMinutes (perMinute : Rat := secondsPerMinute) : Rat := (bedtime-wake : Nat)*perMinute/60
/-- The option for the length of a day: seconds for one game minute. -/
def clocks : List Rat := [4/5,6/5,8/5]
def festivals : List (Nat × String) := [(14,"Launching of the Rafts"),(41,"Night of Fireflies"),(67,"Long Table"),(83,"Lamp Walk")]
def feastDays : List Nat := festivals.map (·.1)
def feastDay (d : Nat) : Bool := feastDays.contains (year.yearDay d)
def allDays : List Nat := List.range year.yearLength

/-! ## Crops and hens -/

/-- A tile costs two energy for the seed and one for the water of each day. The next season kills the crop. -/
def crop (name : String) (season price days : Nat) (again : Option Nat := none) : Grower Sky where
  name := name
  price := price
  gives := [(name,1)]
  days := days
  again := again
  setup := 2
  pool := "field"
  at_ := "field"
  when_ := {seasons := [season]}
  dies := true
  helps := [.rain]
def crops : List (Grower Sky) := [crop "sorrel" 0 15 4,crop "marsh pea" 0 70 8 (some 3),crop "white beet" 0 60 11,crop "sun gourd" 1 30 5,crop "lake pepper" 1 90 7 (some 3),
  crop "star melon" 1 110 12,crop "ember kale" 2 25 5,crop "fog berry" 2 100 7 (some 2),crop "great squash" 2 130 13]
/-- A hen lays an egg after a day with feed. A sad hen lays nothing, and a glad one lays two. -/
def hen : Grower Sky where
  name := "hen"
  price := 40
  gives := [("egg",1)]
  days := 1
  again := some 1
  feed := [("grain",1)]
  work := 0
  at_ := "coop"
  mood := some {high := 100,start := 40,fade := 25,levels := [20,80],deeds := [⟨"care",10,true⟩]}
  bonus := [0,100,200]
def ofSeason (s : Nat) : List (Grower Sky) := crops.filter (·.when_.seasons.contains s)
def sellCrop : List (String × Nat) := [("sorrel",30),("marsh pea",40),("white beet",145),("sun gourd",62),("lake pepper",42),("star melon",265),("ember kale",54),("fog berry",34),("great squash",300)]
/-- What limits the player. -/
inductive Limit where | tiles | coins | energy deriving Repr, DecidableEq
/-- The value of a crop from a day of its season to the end of the season. -/
def worth (g : Grower Sky) (x : Limit × Nat) : Rat :=
  let from_ := year.dayOf (g.when_.seasons.headD 0) x.2
  let s := g.stay year (fun k => (sellCrop.lookup k).getD 0) from_ (from_-x.2+24)
  match x.1 with | .tiles => s.profit | .coins => (s.profit : Rat)/g.price | .energy => (s.profit : Rat)/(max 1 s.effort : Nat)
def moments : List (Limit × Nat) := [Limit.tiles,.coins,.energy].flatMap fun l => [0,4,8,12,16].map (l,·)

/-! ## Fishing. The player holds a button to lift a net ring and keeps the fish inside of it. One tick is a thirtieth of a second. -/

structure Fish where
  name : String
  when_ : When
  sell : Nat
  swims : Tracking.Target
  /-- Catches of 100 that the designer expects of a weak, a usual and a skilled player. -/
  aim : List Nat
  deriving Repr, DecidableEq, Inhabited
def net : Tracking := {ring := 110}
/-- The fishing help of the options. -/
def wideNet : Tracking := {net with ring := 160}
def anglers : List Tracking.Hand := [⟨14,160,5⟩,⟨9,90,5⟩,⟨6,40,5⟩]
def dawn (l : List Nat) (sky : List Sky := []) : When := {seasons := l, sky, to := 720}
def dusk (l : List Nat) (sky : List Sky := []) : When := {seasons := l, sky, from_ := 960}
def fishes : List Fish := [
  ⟨"mudling",{},12,⟨10,60,none⟩,[92,98,100]⟩,⟨"reed perch",dawn [0,1,2],24,⟨20,45,none⟩,[82,95,99]⟩,⟨"silver dace",dusk [0,1,2],28,⟨24,38,none⟩,[71,91,97]⟩,
  ⟨"ice smelt",{seasons := [3]},26,⟨24,38,none⟩,[71,91,97]⟩,⟨"rain eel",{seasons := [0,1,2],sky := [.rain]},48,⟨32,30,none⟩,[48,77,91]⟩,
  ⟨"moon pike",dusk [1,3],95,⟨42,21,none⟩,[14,37,62]⟩]

/-! ## Village map -/

def block (name : String) (x0 x1 y0 y1 : Float) (high : Float := 4) : Solid := .box name ⟨(x0+x1)/2,(y0+y1)/2,high/2⟩ ⟨x1-x0,y1-y0,high⟩
/-- The names of the houses with their borders in meters. -/
def houses : List (String × Float × Float × Float × Float) := [("cottage",6,14,50,57),("coop",26,36,50,57),("shop",54,64,46,55),("forge",70,79,47,56),
  ("inn",85,96,42,53),("mill",55,64,10,18),("infirmary",72,80,22,29),("boathouse",85,94,8,15)]
def village (more : List Solid := []) : Blockout := {runner := {speed := 5,jump := 0}, solids := #[.box "ground" ⟨50,31,-0.5⟩ ⟨104,66,1⟩,
  block "west" (-2) (-1) (-2) 64,block "east" 101 102 (-2) 64,block "south" (-2) 102 (-2) (-1),block "north" (-2) 102 63 64,
  block "hedge south" 46 47 (-1) 28 2,block "hedge north" 46 47 34 63 2,block "stall" 66 70 34 36 2.5] ++
  (houses.map fun (n,a,b,c,d) => block n a b c d) ++ more}
/-- The points where people stand. All doors face the camera in the south. The point of a house lies one meter in front of its door. -/
def spots : List (String × Vec) := [("cottage",⟨10,49,0⟩),("field",⟨20,30,0⟩),("coop",⟨31,49,0⟩),("shop",⟨59,45,0⟩),("forge",⟨75,46,0⟩),("inn",⟨90,41,0⟩),
  ("mill",⟨60,9,0⟩),("infirmary",⟨76,21,0⟩),("boathouse",⟨90,7,0⟩),("plaza",⟨72,38,0⟩),("pier",⟨76,4,0⟩),("orchard",⟨52,24,0⟩)]
/-- The draft had three doors in the north walls. The camera cannot see them. -/
def northDoors : List (String × Vec) := [("mill",⟨60,19,0⟩),("infirmary",⟨76,30,0⟩),("boathouse",⟨90,16,0⟩)]
def spot (n : String) : Vec := (spots.lookup n).getD {}
/-- Steps of one meter between each two points, along the sides of a grid. The real way is at most as long. -/
def steps (level : Blockout) : Std.HashMap (String × String) Nat :=
  let map := nav level (spot "cottage") 130
  .ofList (spots.flatMap fun (a,p) => let far := map.field (map.key p); spots.filterMap fun (b,q) => (far[map.key q]?).map ((a,b),·))
/-- Meters in one game minute. A neighbor walks two meters in a second and the player five. -/
def pace (perSecond : Rat) : Rat := perSecond*secondsPerMinute
def minutes (table : Std.HashMap (String × String) Nat) (perSecond : Rat) (a b : String) : Option Nat :=
  if a == b then some 0 else (table[(a,b)]?).map fun n => ((n : Rat)/pace perSecond).ceil.toNat
def walkway : Std.HashMap (String × String) Nat := steps village

/-- The ground under the feet at each place and on the ways. Each ground has its own step sound. -/
def grounds : List (String × String) := [("cottage","planks"),("field","soil"),("coop","straw"),("shop","cobble"),("forge","cobble"),("inn","cobble"),("mill","grass"),("infirmary","cobble"),
  ("boathouse","planks"),("plaza","cobble"),("pier","planks"),("orchard","grass")]
def stepSounds : List (String × String) := [("planks","hollow knock"),("soil","soft crunch"),("straw","dry rustle"),("cobble","hard tap"),("grass","swish")]

/-! ## Days of a player. Money is a thing with the name "shell". -/

def fishSell : List (String × Nat) := fishes.map fun f => (f.name,f.sell)
def goods : List (String × Nat) := sellCrop ++ fishSell ++ [("egg",22)]
def tilesPerEnergy : List Nat := [1,2]
def pipeTiles : Nat := 8
def shopOpen : When := {weekdays := [0,1,2,3,4],from_ := 540,to := 1080}
def forgeOpen : When := {from_ := 600,to := 1140}
/-- The prices of each level. The forge keeps the can for two days, and the garden waits for the player. -/
def tools : List (String × List Nat) := [("can",[250]),("pipes",[300,400,500]),("coop",[1100])]
def level (k : String) : String := k ++ " level"
/-- Fishing takes 14 energy and half an hour. The skill of the player decides the chance. The box at the cottage buys everything at each hour. -/
def acts (skill : Nat) : List (DayLife.Act Sky) :=
  fishes.map (fun f => {name := "cast " ++ f.name,energy := 14,minutes := 30,gains := [(f.name,1)],odds := f.aim.getD skill 0,at_ := "pier",when_ := f.when_}) ++
  goods.map (fun (k,n) => {name := "sell " ++ k,uses := [(k,1)],gains := [("shell",n)],at_ := "cottage"}) ++
  tools.map (fun (k,_) => {name := "buy " ++ k,uses := if k == "can" then [("can",1)] else [],gains := (level k,1) :: if k == "can" then [("can",1)] else [],after := if k == "can" then 2 else 1,at_ := "forge",when_ := forgeOpen}) ++
  [{name := "grain",uses := [("shell",7)],gains := [("grain",1)],at_ := "shop",when_ := shopOpen},{name := "feast",minutes := 180,most := some 1,at_ := "plaza",when_ := {yearDays := feastDays,from_ := 600,to := 1200}}]
def life (skill : Nat) (shop : List (String × List Nat) := tools) : DayLife Sky where
  calendar := year
  acts := acts skill
  growers := hen :: crops
  coin := "shell"
  -- A tool without a next level has no price, so nobody can buy it.
  tune own a := match shop.find? (fun t => "buy " ++ t.1 == a.name) with
    | some (k,l) => {a with uses := ("shell",l.getD (own (level k)) 1000000) :: a.uses}
    | none => a
  care own g n := if g.pool != "field" then (g.work*n,n) else if own "can" == 0 then (1000,0) else ((n+tilesPerEnergy.getD (own (level "can")) 1-1)/tilesPerEnergy.getD (own (level "can")) 1,(5*n+7)/8)
  helpers own g := if g.pool == "field" then pipeTiles*own (level "pipes") else 0
  room own g := if g.pool == "field" then 63 else 4*own (level "coop")
  way a b := minutes walkway 5 a b
  -- A player who falls asleep outside loses a part of the next day.
  rest s := if s.place == "cottage" then 100 else 60
/-- `tiles` is the largest garden that the player waters by hand, and 24 with the first can. Tiles with pipes come on top. `forget` is the number of days of 100 without any work in the garden, and `casts` the most fights with a fish in one day. A player without
`plans` buys any seed of the season, even too late. `wish` lists the tools that the player wants. -/
structure Farmer where
  name : String
  tiles : Nat
  forget : Nat
  casts : Nat
  skill : Nat
  plans : Bool := true
  wish : List String := ["can","pipes","coop"]
  deriving Repr, Inhabited
def steady : Farmer := ⟨"steady",40,4,4,1,true,["can","pipes","coop"]⟩
def careless : Farmer := ⟨"careless",24,35,1,0,false,["coop","can","pipes"]⟩
def angler : Farmer := ⟨"angler",6,10,5,2,true,["coop","can"]⟩
def farmers : List Farmer := [steady,careless,angler]
abbrev Evening := DayLife.State Sky
def seedDay (day : Nat) : Bool := shopOpen.on year day none && !feastDay day
/-- The crops of each day of the year that still give a profit, the best one for a tile first. -/
def seedList : Array (List (Grower Sky)) := (allDays.map fun d => (((ofSeason (year.season d)).map fun c => (c,worth c (.tiles,year.date d))).filter (0 < ·.2)).mergeSort (fun a b => b.2 ≤ a.2) |>.map (·.1)).toArray
/-- The seed that the player wants today. -/
def seed? (p : Farmer) (s : Evening) : Option (Grower Sky) :=
  if p.plans then (seedList.getD (year.yearDay s.day) []).find? (·.price ≤ s.store.amount "shell") else let all := ofSeason (year.season s.day); all[s.day*7 % max 1 all.length]?
/-- Garden and hens in the morning, then the box, the shop and the forge, then fish, then home. -/
def errands (p : Farmer) (seed : Nat) (s : Evening) : List (String × List DayLife.Do) :=
  let groups := s.groups.zipIdx
  let content := (life p.skill).content s
  -- The hens need grain for the days on which the shop is closed.
  let grain := s.store.amount "grain"
  let hungry := 0 < s.store.amount (level "coop") && grain < 12
  let shells := s.store.amount "shell"
  let free := shells - if hungry then 200 else 60
  let forgets := ((Dice.ofSeed (1000*seed+s.day)).roll 100).1 < p.forget
  let garden : List DayLife.Do := if forgets then [] else
    (groups.filter fun (g,_) => g.kind.pool == "field" && g.ripe).map (.reap ·.2) ++ (if s.sky == some .rain then [] else (groups.filter fun (g,i) => g.kind.pool == "field" && !g.ripe && !content.contains i).map (.tend ·.2)) ++
    if !seedDay s.day then [] else ((seed? p s).map fun c => .start c.name (min ((if s.store.amount (level "can") = 0 then min p.tiles 24 else p.tiles)+pipeTiles*s.store.amount (level "pipes")-DayLife.units s "field") (min (free/c.price) ((s.energy-min s.energy 10)*2/if s.store.amount (level "can") = 0 then 6 else 5)))).toList
  let hens : List DayLife.Do := (groups.filter fun (g,_) => g.kind.name == "hen" && g.ripe).map (.reap ·.2) ++ (groups.filter fun (g,_) => g.kind.name == "hen").map (.tend ·.2) ++ [.start "hen" 4]
  let casts := (s.did.filter fun d => d.1.startsWith "cast").map (·.2) |>.sum
  let bites := fishes.filter fun f => f.when_.at_ year s.day s.sky s.minute
  let reserve := if p.plans then 1500 else 200
  -- A player who plans hands the can in on the last day of a season.
  let want := p.wish.filter fun k => (k != "can" || !p.plans || year.date s.day == 23) && reserve + ((tools.lookup k).getD []).getD (s.store.amount (level k)) 1000000 ≤ shells
  [("field",garden),("coop",if forgets then [] else hens),("plaza",if feastDay s.day then [.act "feast",.wait 600] else []),
    ("forge",if want.isEmpty then [] else want.map (fun k => .act ("buy " ++ k)) ++ [.wait 600]),
    ("shop",if hungry then [.act "grain" 24] ++ if seedDay s.day then [.wait 540] else [] else []),
    ("pier",if casts < p.casts then ((bites[(casts+s.day) % max 1 bites.length]?).map fun f => .act ("cast " ++ f.name)).toList else []),
    ("cottage",(goods.filter fun (k,_) => 0 < s.store.amount k).map fun (k,_) => .act ("sell " ++ k) (s.store.amount k))] ++
    if s.place == "cottage" then [] else [("",[.go "cottage"])]
def firstStore : DayLife.Store := [("shell",300),("can",1)]
/-- The evenings of a year. -/
def play (p : Farmer) (seed : Nat) (days : Nat := 96) (store : DayLife.Store := firstStore) (from_ : Nat := 0) (shop : List (String × List Nat) := tools) : List Evening :=
  let r := life p.skill shop
  r.live (r.errands (errands p seed)) (r.begin_ store "cottage" (.ofSeed seed) from_) days
/-- Shells with the price of all tools. -/
def wealth (s : Evening) : Nat := s.store.amount "shell" + (tools.map fun (k,l) => (l.take (s.store.amount (level k))).sum).sum

/-! ## Machines and trades. The kinds of a trade are names, and "shell" is the money. -/

/-- A machine turns one item into a better one in some days. -/
structure Machine where
  name : String
  takes : String
  days : Nat
  add : Nat
  factor : Rat
  deriving Repr, DecidableEq, Inhabited
def machines : List Machine := [⟨"pickle jar","crop",3,18,1⟩,⟨"still","crop",6,0,3/2⟩,⟨"smoke rack","fish",2,10,1⟩]
def raw : List (String × Nat × String) := sellCrop.map (fun (k,n) => (k,n,"crop")) ++ fishSell.map fun (k,n) => (k,n,"fish")
/-- What one day of the machine adds to an item. -/
def Machine.gain (m : Machine) (x : String × Nat × String) : Rat := if x.2.2 == m.takes then (m.factor*x.2.1+m.add-x.2.1)/m.days else 0
/-- Trades that need no day: the shop sells seeds, flour and wood, and the player crafts and sells. -/
def trades : List (Exchange String) := [⟨[("shell",40)],[("wood",10)]⟩,⟨[("wood",10)],[("shell",20)]⟩,⟨[("shell",25)],[("flour",1)]⟩,⟨[("flour",1)],[("shell",12)]⟩,
  ⟨[("wood",20)],[("crate",1)]⟩,⟨[("crate",1)],[("shell",45)]⟩,⟨[("flour",2)],[("flat bread",1)]⟩,⟨[("flat bread",1)],[("shell",38)]⟩]
def purse (k : String) : Nat := if k == "shell" then 200 else 0
def tradeEnds (l : List (Exchange String)) : Bool := match Exchange.audit l purse 400 with | .bounded cap => cap "shell" ≤ 200 | _ => false

/-! ## Neighbors -/

structure Neighbor where
  name : String
  home : String
  birthday : Nat
  loves : List String
  likes : List String
  /-- The first rule that fits the day gives the stays: a place, its start and its end. -/
  rules : List (When × List (String × Nat × Nat))
  deriving Repr, Inhabited
def feast : When × List (String × Nat × Nat) := ({yearDays := feastDays},[("plaza",600,1200)])
def neighbors : List Neighbor := [
  ⟨"Bettany Marl","shop",9,["marsh pea","sun gourd","fog berry","ice smelt"],["sorrel"],[feast,
    ({weekdays := [5]},[("shop",360,600),("orchard",660,840),("inn",930,1260),("shop",1310,1440)]),({},[("shop",360,1080),("inn",1140,1290),("shop",1340,1440)])]⟩,
  ⟨"Corin Ash","forge",30,["rain eel","lake pepper","great squash","moss stone"],["mudling"],[feast,
    ({weekdays := [2]},[("forge",360,660),("pier",750,1020),("inn",1110,1320),("forge",1370,1440)]),({},[("forge",360,1140),("inn",1200,1320),("forge",1370,1440)])]⟩,
  ⟨"Isolde Fenn","inn",52,["white beet","star melon","ember kale","ice smelt"],["reed perch"],[feast,
    ({weekdays := [0]},[("inn",360,540),("shop",600,720),("inn",780,1440)]),({},[("inn",360,1440)])]⟩,
  ⟨"Perrin Quill","mill",20,["sorrel","sun gourd","ember kale","frost bloom"],["egg"],[feast,
    ({sky := [.rain]},[("mill",360,1440)]),({seasons := [3]},[("mill",360,840),("infirmary",900,1080),("mill",1140,1440)]),
    ({},[("mill",360,840),("orchard",870,1080),("mill",1110,1440)])]⟩,
  ⟨"Osk Vane","infirmary",75,["reed perch","silver dace","fog berry","frost bloom"],["sorrel"],[feast,
    ({weekdays := [3]},[("infirmary",360,600),("mill",660,780),("inn",870,960),("infirmary",1020,1440)]),({},[("infirmary",360,1080),("plaza",1110,1260),("infirmary",1290,1440)])]⟩,
  ⟨"Tamsin Reed","boathouse",91,["marsh pea","star melon","great squash","moon pike"],["white beet"],[feast,
    ({sky := [.rain]},[("boathouse",360,900),("inn",960,1230),("boathouse",1290,1440)]),({},[("pier",420,900),("boathouse",960,1140),("plaza",1200,1290),("boathouse",1350,1440)])]⟩]
def Neighbor.stays (n : Neighbor) (day : Nat) (sky : Option Sky) : List (Stay String String) := ((year.choose? n.rules day sky).getD []).map fun (p,a,b) => ⟨n.name,p,a,b⟩
/-- Every kind of day: each day of the year with each weather that it can have. -/
def kinds : List (Nat × Option Sky) := year.kinds (neighbors.flatMap fun n => n.rules.map (·.1))
def timetable (night : List (Stay String String)) : CaseFile String String := {night, travel := minutes walkway 2}
/-- Hours at which everybody may enter. The other places have no door. -/
def open_ : List (String × When) := [("shop",shopOpen),("forge",forgeOpen),("inn",{from_ := 660,to := 1380}),("mill",{from_ := 540,to := 900}),("infirmary",{from_ := 540,to := 1080}),("boathouse",{from_ := 480,to := 1140})]
def isOpen (place : String) (day : Nat) (sky : Option Sky) (minute : Nat) : Bool := (open_.lookup place).all fun w => !feastDay day && w.at_ year day sky minute
/-- Stays of guests in a house while it is closed. -/
def intruders (day : Nat) (sky : Option Sky) (l : List Neighbor := neighbors) : List (Stay String String) :=
  l.flatMap fun n => (n.stays day sky).filter fun s => s.place != n.home && !(isOpen s.place day sky s.from_ && isOpen s.place day sky (s.to-1))
/-- The minutes of a day at which the player can meet the neighbor. -/
def meeting (n : Neighbor) (day : Nat) (sky : Option Sky) : Nat :=
  ((n.stays day sky).map fun s => ((List.range ((s.to-s.from_)/10)).countP fun k => isOpen s.place day sky (s.from_+10*k))*10).sum

/-! ## Friendship -/

/-- The limit of two gifts starts again on the first day of each week. -/
def friendship : Bond where
  high := 1200
  fade := 3
  levels := (List.range 8).map fun k => 150*(k+1 : Nat)
  deeds := [⟨"talk",12,true⟩,⟨"loved",50,false⟩,⟨"liked",25,false⟩]
  limits := [⟨["loved","liked"],2,6⟩,⟨["talk"],1,1⟩]
def daily (_ : Nat) : List String := ["talk","loved"]
def relaxed (day : Nat) : List String := (if day % 2 == 0 then ["talk"] else []) ++ if day % 6 == 2 then ["liked"] else []

/-! ## Things, their sources and the five lamps -/

def sources : List (Almanac.Source String Sky) := (hen :: crops).flatMap (fun g => g.sources (if g.name == "hen" then ["coop","grain"] else [])) ++ fishes.map (fun f => ⟨f.name,f.when_,[],0,false⟩) ++
  [⟨"moss stone",{},[],0,false⟩,⟨"frost bloom",{seasons := [3]},[],0,false⟩,⟨"driftwood",{},[],0,false⟩,⟨"mint",{seasons := [0,1]},[],0,false⟩,⟨"nutshell",{seasons := [2]},[],0,false⟩,⟨"grain",shopOpen,[],0,false⟩,
   ⟨"coop",{first := 45},[],0,false⟩,⟨"pickled gourd",{first := 30},["sun gourd"],3,false⟩,⟨"smoked perch",{first := 20},["reed perch"],2,false⟩,⟨"squash wine",{first := 50},["great squash"],6,false⟩]
def earliest (thing : String) (start : Nat := 0) : Option Nat := year.earliest sources start 5 thing
def lamps : List (String × List String) := [("Lamp of Reeds",["sorrel","marsh pea","mint","reed perch"]),("Lamp of Noon",["sun gourd","star melon","silver dace","moss stone"]),
  ("Lamp of Smoke",["smoked perch","ember kale","nutshell","driftwood"]),("Lamp of Barrels",["egg","pickled gourd","squash wine"]),("Lamp of Ice",["ice smelt","frost bloom","moon pike"])]
/-- The day of the last lamp for a player who brings at most one thing in `rest` days. -/
def restoring (rest : Nat) : Option Nat := (year.collect? sources rest 0 5 (lamps.flatMap (·.2))).bind fun l => l.getLast?.map (·.2)

/-! ## Lines of talk -/

/-- `hints` names the loved gifts that the line gives away. -/
structure Line where
  text : String
  when_ : When := {}
  hearts : Nat := 0
  hints : List String := []
  deriving Repr, DecidableEq, Inhabited
def rainy : When := {sky := [.rain]}
def in_ (s : Nat) : When := {seasons := [s]}
def lines : List (String × List Line) := [
  ("Tamsin Reed",[⟨"The lake is awake before you are.",{},0,[]⟩,⟨"A net with one hole is a net with a door.",{},0,[]⟩,⟨"My mother rowed the lamp oil over, every week.",{},0,[]⟩,⟨"Rain brings the eels up. They like the noise.",rainy,0,[]⟩,
    ⟨"Peas from the marsh, still cold. That is a breakfast.",in_ 0,0,["marsh pea"]⟩,⟨"Pike hunt when the sun is low. So do I.",in_ 1,0,["moon pike"]⟩,⟨"Squash keeps longer than promises. I like that in a squash.",in_ 2,0,["great squash"]⟩,
    ⟨"The ice talks at night. You get used to it.",in_ 3,0,[]⟩,⟨"You tie that knot like she did.",{},3,[]⟩,⟨"Take the small boat when you like. It knows you.",{},5,[]⟩,⟨"The raft that wins is the one that floats.",{seasons := [0],weekdays := [1,2,3]},0,[]⟩]),
  ("Corin Ash",[⟨"Mind the sparks.",{},0,[]⟩,⟨"A dull hoe makes a long morning.",{},0,[]⟩,⟨"I fish on the third day. Badly.",{weekdays := [1,2]},0,[]⟩,⟨"The old lamp frames are good iron. Bring me the parts.",{},0,[]⟩,
    ⟨"Rain on the roof, eel in the pan. A good day.",rainy,0,["rain eel"]⟩,⟨"Thaw rust is the worst rust.",in_ 0,0,[]⟩,⟨"Cold iron, cold fingers.",in_ 3,0,[]⟩,⟨"Peppers from the lake side burn best. Bring two.",in_ 1,0,["lake pepper"]⟩,⟨"I once left this village. For a day.",{},2,[]⟩,
    ⟨"I made you a better handle. Do not thank me.",{},4,[]⟩,⟨"Fog berries stain. Ask my apron.",in_ 2,0,[]⟩]),
  ("Bettany Marl",[⟨"Prices are on the door. So is the cat.",{},0,[]⟩,⟨"The ferry brought string again. Nobody ordered string.",{},0,[]⟩,⟨"I count the jars twice. The jars know why.",{},0,[]⟩,⟨"On my free day I sit in the orchard and sell nothing.",{},0,[]⟩,
    ⟨"Marsh peas. I eat them from the sack, so never tell my customers.",in_ 0,0,["marsh pea"]⟩,⟨"A sun gourd on the counter, and the whole shop smells of noon.",in_ 1,0,["sun gourd"]⟩,⟨"Fog berries on toast. That is all I want from Amber.",in_ 2,0,["fog berry"]⟩,
    ⟨"You may stand behind the counter. Do not tell Corin.",{},4,[]⟩]),
  ("Isolde Fenn",[⟨"Sit. The soup decides when it is ready.",{},0,[]⟩,⟨"Every chair here has a name on it. Yours is new.",{},0,[]⟩,⟨"I sang once in the city. The city clapped politely.",{},0,[]⟩,⟨"If the lamps burned, the ferry would stop here at night.",{},0,[]⟩,
    ⟨"White beet makes the best soup, and nobody believes me.",in_ 0,0,["white beet"]⟩,⟨"Save me a star melon. I pay in stories.",in_ 1,0,["star melon"]⟩,⟨"Smelt from the ice, a hot pan, no words.",in_ 3,0,["ice smelt"]⟩,
    ⟨"I wrote a verse about you. It does not rhyme yet.",{},5,[]⟩]),
  ("Perrin Quill",[⟨"The wheel turns, and I turn with it.",{},0,[]⟩,⟨"Flour gets into every book I own.",{},0,[]⟩,⟨"I keep a list of birds. The list keeps me.",{},0,[]⟩,⟨"The mill was a lighthouse first. Look at the stairs.",{},0,[]⟩,
    ⟨"Sorrel is sour and honest. My favorite kind of leaf.",in_ 0,0,["sorrel"]⟩,⟨"Rain days are reading days.",rainy,0,[]⟩,⟨"The frost bloom opens for an hour. I would trade a week for one.",in_ 3,0,["frost bloom"]⟩,
    ⟨"I put your garden into my map of birds.",{},3,[]⟩]),
  ("Osk Vane",[⟨"Drink water. That is most of medicine.",{},0,[]⟩,⟨"I was a ship doctor. The ship was healthier than the crew.",{},0,[]⟩,⟨"Come early. After noon I only have opinions.",{},0,[]⟩,⟨"The plaza bench cures more than I do.",{},0,[]⟩,
    ⟨"Silver dace with salt. I prescribe it to myself.",{seasons := [0,1]},0,["silver dace"]⟩,⟨"Fog berries are good for the eyes. I made that up, but I love them.",in_ 2,0,["fog berry"]⟩,⟨"Ice and pride, the two causes of broken wrists.",in_ 3,0,[]⟩,
    ⟨"You sleep too little. I say it because I like you.",{},4,[]⟩])]
/-- The person, the day with its weather, and the hearts. -/
structure Meeting where
  day : Nat
  sky : Option Sky
  hearts : Nat
def pool (l : List Line) : Chatter Line Meeting := {lines := l,fits := fun l m => l.when_.on year m.day m.sky && l.hearts ≤ m.hearts,apart := 3}
def linesOf (who : String) : List Line := (lines.lookup who).getD []
/-- The meetings of a player who talks and gives gifts on each day of a year. -/
def visits (seed : Nat) : List Meeting :=
  let hearts := ((friendship.begin_ :: friendship.run daily 95).map (·.best)).toArray
  (allDays.foldl (init := (([] : List Meeting),Dice.ofSeed seed)) fun (out,d) day => let (sky,d) := year.roll day d; (⟨day,sky,hearts.getD day 0⟩ :: out,d)).1.reverse
/-- Every meeting that the game allows. -/
def anyVisit : List Meeting := kinds.flatMap fun (d,s) => [0,8].map (⟨d,s,·⟩)
def talks (who : String) : List (List (Option Nat)) := (List.range 5).map fun s => (pool (linesOf who)).run (visits (fresh+s))

/-! ## House and field. Lengths are cells of one meter. -/

/-- Furniture by its size. The place at the door and the soil stop nobody, but nothing can stand on them. -/
inductive Thing where | doorway | bed | stove | table | shelf | chest | soil | head | shed | hive deriving Repr, DecidableEq, Inhabited
def Thing.form : Thing → Placement.Form Unit
  | .doorway | .soil => {cells := [(0,0)],solid := false}
  | .bed => {cells := Placement.box 2 2}
  | .table | .chest => {cells := Placement.box 2 1}
  | .shelf => {cells := Placement.box 1 2}
  | .shed => {cells := Placement.box 3 2,clear := [(1,2)]}
  | _ => {cells := [(0,0)]}
abbrev Layout := List (Placement.Piece Thing)
def room : Placement.Rules Thing Unit := {form := Thing.form,inside := (Placement.box 8 6).contains}
def door : Placement.Cell := (3,0)
/-- The rule of the game for a new piece: no fault, and the player still reaches each piece from the door. -/
def fits (r : Placement.Rules Thing Unit) (door : Placement.Cell) (l : Layout) (p : Placement.Piece Thing) : Bool := r.faults (l ++ [p]) == [] && r.unreached (l ++ [p]) door == []
def firstRoom : Layout := [⟨.doorway,door,0⟩,⟨.bed,(6,4),0⟩,⟨.stove,(0,5),0⟩,⟨.table,(2,3),0⟩,⟨.shelf,(0,2),0⟩]
/-- A player who puts furniture at random places. With `rule` the game refuses a piece that does not fit. Without it only overlaps are refused. -/
def clutter (rule : Bool) (seed : Nat) : Layout := ((List.range 14).foldl (init := (firstRoom.take 2,Dice.ofSeed seed)) fun (l,d) _ =>
  let (x,d) := d.roll 8
  let (y,d) := d.roll 6
  let (k,d) := d.roll 3
  let p : Placement.Piece Thing := ⟨[Thing.stove,.chest,.shelf].getD k .stove,(x,y),0⟩
  (if if rule then fits room door l p else room.faults (l ++ [p]) == [] then l ++ [p] else l,d)).1
/-- The field with a yard. Row 3 is the path. A pipe head waters the eight cells around it. -/
def yard : Placement.Rules Thing Unit := {form := Thing.form,inside := (Placement.box 14 7).contains,stands := fun k c => c.2 != 3 || k == .hive && c.1 == 13}
def heads : Layout := [(1,1),(4,1),(7,1)].map (⟨.head,·,0⟩)
def beds : Layout := ((Placement.box 9 3).filter fun c => !(heads.map (·.at_)).contains c).map (⟨.soil,·,0⟩)
def sheds : Option Layout := yard.arrange? [.shed,.shed,.hive] (Placement.box 14 7) (heads ++ beds) (ok := fun l => yard.unreached l (0,3) == [])
def playerWidth : Rat := 3/5

/-! ## View -/

/-- The camera looks north and down from the south of the player. It never turns. -/
def view (p : Vec) (back : Float := 7) (up : Float := 13) : Viewpoint := {at_ := p + ⟨0,-back,up⟩, aim := p + ⟨0,0,0.8⟩, tall := 45}
/-- Free places of the village on which a house hides the head of the player. -/
def unseen (level : Blockout) (back up : Float) : Nat :=
  let scene := Scene.blocks level
  let map := nav level (spot "cottage") 130
  map.floor.toList.countP fun (k,_) => let p := map.place k; !(view p back up).sees scene (p + ⟨0,0,1.6⟩)

/-! ## Controls and feel -/

inductive Act where | move | tool | use | swap | bag | run deriving Repr, BEq, DecidableEq
def pad : Grasp Act := ⟨"pad",[⟨.move,"left stick","left thumb"⟩,⟨.tool,"X","right thumb"⟩,⟨.use,"A","right thumb"⟩,⟨.swap,"R1","right index"⟩,⟨.bag,"Y","right thumb"⟩,⟨.run,"L2","left index"⟩]⟩
def touch : Grasp Act := ⟨"touch",[⟨.move,"left half","left thumb"⟩,⟨.tool,"big button","right thumb"⟩,⟨.use,"tap on the thing","right thumb"⟩,⟨.swap,"belt","right thumb"⟩,⟨.bag,"bag","right thumb"⟩]⟩
def moments_ : List (List Act) := [[.move,.tool],[.move,.use],[.move,.swap],[.move,.run]]
/-- The cell that a tool hits: one meter ahead of the player, and the greater part of the direction decides. -/
def target (p dir : Float × Float) : Int × Int :=
  let (dx,dy) := if dir.1.abs ≥ dir.2.abs then (if dir.1 < 0 then -1 else 1,0) else (0,if dir.2 < 0 then -1 else 1)
  (p.1.floor.toInt64.toInt+dx,p.2.floor.toInt64.toInt+dy)
structure Swing where
  name : String
  /-- Ticks of a sixtieth of a second from the press to the effect, and to the next press. -/
  hit : Nat
  free : Nat
  deriving Repr, DecidableEq
def swings : List Swing := [⟨"hoe",11,24⟩,⟨"can",8,18⟩,⟨"axe",14,30⟩,⟨"rod",12,30⟩]
/-- Seconds to water a row of tiles, with a step of one meter after each `wide` tiles. -/
def rowSeconds (tiles wide : Nat) : Rat := let n := (tiles+wide-1)/wide; n*((swings.find? (·.name == "can")).elim 0 (·.free))/60 + n*wide/5

/-- A press during a swing waits for eight ticks. `early` is the time from the press to the end of the swing. -/
def buffered (early : Nat) : Bool := (InputBuffer.firstEligible? ⟨early,early+1000,by omega⟩ 0 8 0).isSome

/-! ## Interface -/

def token {A : Type} (name : String) (value : A) (means : String) : Menu.Token A := ⟨name,value,means⟩
def style : Menu.Style where
  colors := [token "ink" ⟨30,26,24⟩ "text",token "paper" ⟨250,243,224⟩ "plate",token "moss" ⟨52,92,60⟩ "ground",token "dry" ⟨214,178,122⟩ "dry soil",token "wet" ⟨84,56,38⟩ "watered soil",
    token "ripe" ⟨250,214,60⟩ "ripe crop",token "green" ⟨66,120,48⟩ "growing crop"]
  faces := [token "body" {size := 34} "sentences",token "title" {size := 64} "titles"]
  sounds := [token "soft tap" 4 "cursor",token "shell" 14 "sale",token "wood knock" 8 "refused"]
def look : Menu.Look := style.look
def row (i : Nat) (text : String) : Menu.Element where
  name := s!"row {i}"
  shape := .box 460 (260+90*i) 1000 74
  fill := .flat "paper"
  labels := [{text, face := "body", ink := "ink", at_ := ⟨490,(276+90*i : Nat)⟩, width := 940}]
  opens := some text
  order := i+2
def evening : Menu.Screen where
  name := "evening"
  width := 1920
  back := .flat "moss"
  elements := {name := "title", shape := .box 460 110 1000 120, fill := .flat "paper", order := 1, labels := [{text := "End of the day", face := "title", ink := "ink", at_ := ⟨490,130⟩, width := 940}]} ::
    ["Garden 420","Lake 96","Hens 60","Tomorrow: rain, shop closed","Sleep"].zipIdx.map fun (t,i) => row i t
def tv : Menu.Device := {name := "tv", height := 68, distance := 250, arc := 16}
def pages : Menu.Nav := {roots := ["garden","shop","gift"], pages := [
  {name := "garden", entries := [], idle := "Nothing here.", keys := [(.back,⟨"bag",.go "bag",false,none⟩)], closes := false},
  {name := "bag", columns := 8, entries := (List.range 24).map fun i => ⟨s!"slot {i}",.go "thing",false,none⟩},
  {name := "thing", entries := [⟨"hold",.act "hold" 2,false,none⟩,⟨"throw away",.go "sure",false,none⟩], remembers := false},
  {name := "sure", entries := [⟨"keep",.act "keep" 1,false,none⟩,⟨"throw",.act "throw" 2,true,none⟩], asks := true, remembers := false},
  {name := "shop", entries := [⟨"buy",.go "seeds",false,none⟩,⟨"sell",.go "sell",false,none⟩,⟨"sell all crops",.act "sell all",false,none⟩], closes := false},
  {name := "seeds", entries := (List.range 3).map fun i => ⟨s!"seed {i}",.act s!"buy {i}",false,none⟩},
  {name := "sell", columns := 8, entries := (List.range 24).map fun i => ⟨s!"slot {i}",.act s!"sell {i}",false,none⟩},
  {name := "gift", entries := [⟨"give",.act "give" 1,false,none⟩,⟨"talk",.act "talk" 1,false,none⟩]}]}
def bag : StackBag String := ⟨24,fun k => if ["can","hoe","axe","rod"].contains k then 1 else 40⟩
/-- What a player carries on a full day of the first year. -/
def fullDay : List (String × Nat) := [("can",1),("hoe",1),("axe",1),("rod",1)] ++ ((ofSeason 1).map fun c => (c.name,45)) ++ [("mudling",4),("rain eel",2),("driftwood",30),("egg",8)]

/-! ## Sound. Each important event has a sound and a picture. -/

inductive Signal where | sound | picture | shake deriving Repr, BEq, DecidableEq
def signals : List (String × List Signal) := [("bite",[.sound,.picture,.shake]),("late hour",[.sound,.picture]),("dry soil",[.picture]),("ripe crop",[.picture]),("no energy",[.sound,.picture]),("rain tomorrow",[.picture])]
/-- Music by season with its hours. The night has one theme for all seasons. -/
def music : List (String × When) := ["reeds","cicadas","barrels","glass"].zipIdx.map (fun (n,i) => (n,{seasons := [i],to := 1140})) ++ [("lanterns",{from_ := 1140})]

/-! ## New things in the first year and the first session -/

/-- Some years of the steady player. -/
def steadyYears : List (List Evening) := (List.range 20).map fun i => play steady (fresh+i)
/-- The median day on which the steady player has a tool. -/
def owns (k : String) : Nat := ((luck (steadyYears.map fun l => (l.findIdx? fun s => 0 < s.store.amount (level k)).getD 999)).map (·.2.1)).getD 999
/-- These days follow from the rules and from the simulated player. -/
def computed : List (Nat × String) := crops.filterMap (fun c => if c.days ≤ 4 then (earliest c.name).map (·,"first " ++ c.name) else none) ++ (List.range' 1 3).map (fun k => (24*k,year.seasonName (24*k))) ++ festivals ++
  [(owns "can","better can"),(owns "pipes","pipes"),(owns "coop","hens")]
/-- These days are a choice of the designer. -/
def chosen : List (Nat × String) := [(0,"garden"),(2,"fishing"),(8,"lamp plans"),(21,"orchard path"),(32,"pickle jar"),(44,"small boat"),(50,"still"),(56,"smoke rack"),(63,"second house room"),(79,"skates"),(88,"old causeway"),(93,"letters")]
def news : List (Nat × String) := computed ++ chosen
def weeks : List (List String) := (List.range 16).map fun w => (news.filter fun n => n.1/6 == w).map (·.2)
def flow : Flow := {quiet := 240, push := 300, slack := 6, beats := [
  {name := "Arrival by boat", seconds := 60, role := .story, strain := 0, reward := "the key of the cottage", story := "The lamps of the causeway are dark.", art := ["mist","oars","reeds"]},
  {name := "Till six tiles", seconds := 90, role := .teach, skill := "till", strain := 1, reward := "six dark tiles", art := ["hoe in wet soil"]},
  {name := "Plant sorrel", seconds := 60, role := .teach, skill := "plant", strain := 1, reward := "a green row", art := ["seed rattle"]},
  {name := "Water the row", seconds := 90, role := .teach, skill := "water", strain := 1, reward := "dark wet soil", art := ["water on leaves"]},
  {name := "Walk to the village", seconds := 120, role := .rest, strain := 1, reward := "first names", story := "Tamsin knew the last gardener.", art := ["gulls","forge hammer"]},
  {name := "First sleep", seconds := 45, role := .rest, strain := 0, reward := "a saved day", art := ["lantern theme"]},
  {name := "Second morning", seconds := 150, role := .test, skill := "water", strain := 2, reward := "energy left over", art := ["rooster"]},
  {name := "A rod from Tamsin", seconds := 150, role := .teach, skill := "fish", strain := 3, reward := "the first mudling", art := ["pier planks","splash"]},
  {name := "Three days of garden", seconds := 240, role := .test, skill := "till", strain := 2, reward := "a larger field", art := ["reeds theme"]},
  {name := "First harvest", seconds := 60, role := .test, skill := "plant", strain := 2, reward := "sorrel and coins", art := ["pop of a root"]},
  {name := "Evening at the pier", seconds := 150, role := .twist, skill := "fish", strain := 4, reward := "a silver dace", art := ["low sun on water"]}]}

/-! ## Statements of the brief -/

/-- Shells and tools of the steady player at the end of each season. In 1000 years of the simulation, about two of 100 lie outside of each pair. -/
def wealthGoal : List (Nat × Nat) := [(2700,4900),(10500,19700),(26300,37200),(31100,45400)]
def rich (p : Farmer := steady) (runs : Nat := 60) : Bool := let l := (List.range runs).map fun i => (play p (fresh+2000+i)).toArray
  wealthGoal.zipIdx.all fun ((a,b),k) => 9*runs ≤ 10*l.countP fun e => (e[24*k+23]?).any fun s => a ≤ wealth s && wealth s ≤ b
/-- Shells at the end of the year that a tool adds, the mean of `years` pairs of years with the same seeds. The gain of one year with the better can varies by about 2800 shells, so it needs 60 pairs. -/
def toolGain (k : String) (shop : List (String × List Nat) := tools) (years : Nat := if k == "can" then 60 else 20) : Rat :=
  let shells (p : Farmer) (i : Nat) : Int := (((play p (fresh+i) 96 firstStore 0 shop).getLast?.map (·.store.amount "shell")).getD 0 : Nat)
  ((List.range years).map fun i => ((shells steady i - shells {steady with wish := steady.wish.filter (· != k)} i : Int) : Rat)).sum/years
/-- Starting days from which a player with a can and nothing else cannot pay for a seed three days later. The player only fishes. -/
def broke (casts : Nat) : List Nat := allDays.filter fun d =>
  ((play {careless with casts,forget := 0,tiles := 0,wish := []} (fresh+d) 3 [("can",1)] d).getLast?.map (·.store.amount "shell")).getD 0 < 30
/-- The planned first day. -/
def firstDay (tiles : Nat := 6) : List (Nat × DayLife.No) := ((life 1).follow ((life 1).begin_ firstStore "cottage") [.go "field",.start "sorrel" tiles,.tend 0,.go "pier",.act "cast mudling" 3,.go "cottage"]).2
/-- Minutes from the place to the bed for a player without energy. -/
def wayHome (place : String) : Option Nat :=
  match (life 1).step {(life 1).begin_ [] place with energy := 0} (.go "cottage") with | .ok s => some (s.minute-wake) | .error _ => none
/-- On a festival day the player does all work and is at the feast. -/
def feasts (r : Farmer) (l : List Evening) : Bool := (l.filter fun e => feastDay e.day).all fun e => e.did.any (·.1 == "feast") && (e.sky == some .rain || ((life r.skill).content e).length == e.groups.length)
/-- Eggs of four hens on each day, for a habit of feeding. -/
def eggs (feeds : Nat → Bool) (days : Nat) : List Nat := ((List.range days).foldl (init := (([] : List Nat),some (hen.plant 4 0))) fun (out,g) d => match g with
  | none => (0 :: out,none)
  | some g => let (l,g) := g.reap; ((l.map (·.2)).sum :: out,g.bind (·.night year (some .dry) (feeds d) (d+1)))).1.reverse
/-- The part of the crops of a year that three jars can take, in percent. -/
def jarred (l : List Evening) : Nat :=
  let sold := (l.flatMap fun e => e.did.filter fun d => sellCrop.any fun c => "sell " ++ c.1 == d.1).map (·.2) |>.sum
  100*(3*(72/3))/max 1 sold
def morning (tiles : Nat) : Nat :=
  let way (a b : String) := (minutes walkway 5 a b).getD 1000
  wake + way "cottage" "field" + (rowSeconds tiles 1/secondsPerMinute).ceil.toNat + way "field" "shop"
/-- The simulated catches of 100 differ from the expected ones by at most `slack`. -/
def aimed (first slack : Nat) (runs : Nat := 400) : Bool := fishes.all fun f => anglers.zipIdx.all fun (a,i) => ((net.won f.swims a runs first : Int) - (runs*f.aim.getD i 0/100 : Nat)).natAbs ≤ slack*runs/100
def pike (net : Tracking) (kind : Nat) : Nat := match fishes[5]?,anglers[kind]? with | some f,some a => net.won f.swims a 400 (fresh+1000) | _,_ => 0
def hidden (l : List (String × Vec)) : List String :=
  let scene := Scene.blocks village
  (l.filter fun (_,p) => !(view p).sees scene (p + ⟨0,0,1.6⟩)).map (·.1)
def toggled : List (Hold.Input String) := [.key ⟨"X",true⟩,.key ⟨"X",false⟩]
def named (who : String) : List String := (linesOf who).flatMap (·.hints)

def brief : List (Brief Nat) := [
  ⟨1,"Calendar and clock",[``year,``festivals,``clocks],[
    .sample "A day lasts between twelve and eighteen minutes" (12 ≤ dayMinutes && dayMinutes ≤ 18),
    .sample "The longest option doubles the day, and a fight with a fish fits its half hour at each option" (dayMinutes (clocks.getLastD 0) == 2*dayMinutes &&
      clocks.all fun c => fishes.all fun f => anglers.all fun a => (net.ticks f.swims a : Rat)/30 ≤ 30*c),
    .sample "Each season has one festival, and no birthday falls on it" ((List.range 4).all fun k => festivals.countP (fun f => year.season f.1 == k) == 1 && neighbors.all fun n => !feastDay n.birthday)]⟩,
  ⟨2,"Weather",[``year],[
    .sample "Ten days without rain in a row are rarer than one in ten in Thaw" (year.runChance (· != .rain) 10 0 24 < 1/10),
    .sample "Five rainy days in a row are rarer than one in eight in Thaw and in Amber" (year.runChance (· == .rain) 5 0 24 < 1/8 && year.runChance (· == .rain) 5 48 24 < 1/8)]⟩,
  ⟨3,"Crops",[``crops,``moments],[
    .sample "Each crop is the best one under some limit of tiles, coins or energy" ([0,1,2].all fun s => let all := ofSeason s; all.all fun c => moments.any fun m => (rivals all (worth · m)).contains c),
    .sample "No crop is the best one under every limit" ([0,1,2].all fun s => dominant (ofSeason s) moments worth == []),
    .sample "Each crop has a last day for its seed, and that day is not in the first week" (crops.all fun c => (c.lastStart? year).any fun d => 8 ≤ year.date d && (c.harvests year (d+1) 96).isEmpty)]⟩,
  ⟨4,"Tools and energy",[``tools,``life],[
    .sample "The first day has energy for six tiles and three fights with a fish" (firstDay == []),
    .sample "A player without energy gets home from each place within 35 minutes of the game" (spots.all fun (p,_) => p == "cottage" || (wayHome p).any (· ≤ 35)),
    .sample "Each kind of player sleeps at home on each day" (farmers.all fun p => (List.range 5).all fun s => (play p (fresh+s)).all (·.place == "cottage")),
    .sample "On average, each tool pays its price back within the first year" (tools.all fun (k,_) => 0 < toolGain k)]⟩,
  ⟨5,"Money",[``farmers,``wealthGoal],[
    .sample "The steady player ends each season inside the limits in nine of ten years" rich,
    .sample "The careless player owns more after a year than at its start in nine of ten runs" (36 ≤ (List.range 40).countP fun s => (play careless (fresh+4000+s)).getLast?.any fun e => 300 < wealth e),
    .sample "A player without shells and seeds pays for a seed three days later, for 92 of the 96 days of the year or more" ((broke 2).length ≤ 4),
    .sample "Without fish the same player stays without shells" ((broke 0).length == 96)]⟩,
  ⟨6,"Trades, machines and hens",[``trades,``machines,``hen],[
    .sample "No trade without time gives a profit" (tradeEnds trades),
    .sample "Each machine is the best one for some thing" (machines.all fun m => raw.any fun g => 0 < m.gain g && machines.all fun o => o.gain g ≤ m.gain g),
    .sample "Three jars take less than a quarter of the crops, so the raw sale stays the main income" (steadyYears.all fun l => jarred l < 25),
    .sample "Fed hens earn more than their feed, and one missed day costs less than two days of eggs" (let all := (eggs (fun _ => true) 20).sum; 4*7*20 < 22*all && all < (eggs (· != 10) 20).sum + 16)]⟩,
  ⟨7,"Fishing",[``fishes,``anglers,``net],[
    .sample "Each kind of player catches about as many fish as the design says" (aimed (fresh+5000) 9 && aimed (fresh+6000) 9),
    .sample "The hardest fish is possible for a weak player and not certain for a skilled one" (20 ≤ pike net 0 && pike net 2 ≤ 320),
    .sample "The fishing help doubles the catches of a weak player" (2*pike net 0 ≤ pike wideNet 0),
    .sample "Each kind of day has a second fish" ((year.kinds (fishes.map (·.when_))).all fun (d,s) => (fishes.drop 1).any (·.when_.on year d s))]⟩,
  ⟨8,"Village",[``village,``spots,``grounds],[
    .sample "The solids are valid and do not cut each other" (village.issues.isEmpty && (overlaps village).isEmpty),
    .sample "Each place has a way to each other place" (spots.all fun (a,_) => spots.all fun (b,_) => (minutes walkway 5 a b).isSome),
    .sample "After the water for forty tiles the player reaches the shop before nine" (morning 40 ≤ 540)]⟩,
  ⟨9,"Neighbors",[``neighbors,``open_,``timetable],[
    .sample "Nobody is late or in two places on any kind of day" (((kinds.map fun (d,s) => neighbors.flatMap (·.stays d s)).eraseDups).all fun l => (timetable l).issues == []),
    .sample "Each neighbor has a plan for each kind of day, and no rule is hidden" (neighbors.all fun n => year.uncovered n.rules == [] && year.idleRules n.rules == []),
    .sample "Nobody visits a closed house" (kinds.all fun (d,s) => (intruders d s).isEmpty),
    .sample "The player can meet each neighbor for five hours on each day" (neighbors.all fun n => kinds.all fun (d,s) => 300 ≤ meeting n d s),
    .sample "The seed shop is never closed on two days in a row" (allDays.all fun d => seedDay d || seedDay (d+1)),
    .sample "A player who never forgets the garden waters, feeds and visits the feast on each festival day" ((List.range 10).all fun s => let p := {steady with forget := 0}; feasts p (play p (fresh+7000+s)))]⟩,
  ⟨10,"Friendship and gifts",[``friendship,``neighbors],[
    .sample "A daily friend has all hearts in the second season" ((friendship.daysTo? daily 8).any fun d => 24 < d && d ≤ 48),
    .sample "A relaxed friend has all hearts in the second year" ((friendship.daysTo? relaxed 8).any fun d => 96 < d && d ≤ 192),
    .sample "Each neighbor loves something that each season offers" (neighbors.all fun n => (List.range 4).all fun k => n.loves.any fun t => (earliest t (24*k)).any (· < 24*(k+1))),
    .sample "Each neighbor gives a loved gift away in a line, and no hint is wrong" (neighbors.all fun n => !(named n.name).isEmpty && (named n.name).all n.loves.contains)]⟩,
  ⟨11,"Lines of talk",[``lines,``pool,``talks],[
    .sample "Each neighbor has something to say in each meeting" (neighbors.all fun n => (talks n.name).all fun r => Chatter.silences r == []),
    .sample "No line comes back within three days" (neighbors.all fun n => (talks n.name).all fun r => (Chatter.echo? r).all (4 ≤ ·)),
    .sample "Each line has a day on which it can come" (neighbors.all fun n => (pool (linesOf n.name)).never anyVisit == []),
    .sample "A daily visitor hears each line within a year" (neighbors.all fun n => (pool (linesOf n.name)).unheard (talks n.name) == []),
    .review "Read all lines aloud. Ask a reader which neighbor says which line."]⟩,
  ⟨12,"Five lamps",[``lamps,``sources],[
    .sample "Each thing of the lamps exists in the first year" (lamps.all fun (_,l) => l.all fun t => (earliest t).any (· < 96)),
    .sample "A missed thing comes back within a year and eight days" (lamps.all fun (_,l) => l.all fun t => (year.longestWait? sources t 0 96 5).any (· ≤ 104)),
    .sample "The first lamp burns in the first season and the last one not before Frost" ((lamps.head?.any fun x => x.2.all fun t => (earliest t).any (· < 24)) &&
      lamps.getLast?.any fun x => x.2.any fun t => (earliest t).any (72 ≤ ·)),
    .sample "A relaxed player finishes the lamps in the second or early in the third year" ((restoring 6).any fun d => 96 < d && d ≤ 240)]⟩,
  ⟨13,"New things",[``computed,``chosen],[.sample "Each week of the first year brings one to three new things" ((crowdedDebuts weeks 3).isEmpty && weeks.all (!·.isEmpty))]⟩,
  ⟨14,"House and garden",[``room,``yard,``heads],[
    .sample "The player reaches each piece of the first room" (room.faults firstRoom == [] && room.unreached firstRoom door == []),
    .sample "The rule for furniture keeps each piece in reach in random rooms" ((List.range 100).all fun s => room.unreached (clutter true (fresh+s)) door == []),
    .sample "Without the rule many random rooms lock a piece away" (10 ≤ (List.range 100).countP fun s => room.unreached (clutter false (fresh+s)) door != []),
    .sample "The first pipes water each tile of three rows" (Placement.uncovered (beds.map (·.at_)) (heads.map (·.at_)) 1 == []),
    .sample "Two sheds and a hive have room next to the garden, the path stays free, and it is wider than the player" (sheds.isSome && playerWidth < 1)]⟩,
  ⟨15,"View",[``view,``northDoors],[
    .sample "The camera sees a person at each door" (hidden spots == []),
    .sample "The camera hides the three doors of the draft" ((hidden northDoors).length == 3),
    .sample "Houses hide the player on at most one of twenty free places" (20*unseen village 7 13 ≤ 5476),
    .review "Test whether a cut through the house helps at the hidden places."]⟩,
  ⟨16,"Controls and feel",[``pad,``touch,``swings,``buffered],[
    .sample "No two actions of one moment need the same finger" ((pad.faults moments_).isEmpty && (touch.faults moments_).isEmpty),
    .sample "Only the touch screen has an action without a key, and it is running" (pad.missing [.move,.tool,.use,.swap,.bag,.run] == [] && touch.missing [.move,.tool,.use,.swap,.bag,.run] == [.run]),
    .sample "Each tool acts within a quarter of a second" (swings.all fun x => x.hit ≤ 15 && x.hit < x.free),
    .sample "Forty tiles need less than half a minute" (rowSeconds 40 1 ≤ 30),
    .sample "The tool hits the cell ahead of the player" (target (3.5,2.5) (0.9,0.3) == (4,2) && target (3.5,2.5) (0.2,-0.8) == (3,1)),
    .sample "A press in the last eighth of a second of a swing counts" (buffered 7 && !buffered 9 && swings.all fun x => 8 < x.free),
    .sample "In the toggle mode one press waters until the next one" ((ControlMode.toggle.run "X" toggled).active && !(ControlMode.hold.run "X" toggled).active)]⟩,
  ⟨17,"Interface",[``pages,``evening,``bag],[
    .sample "The evening board has no fault and its text is large enough" ((evening.faults look).isEmpty && (tv.small style).isEmpty),
    .sample "The menus have no trap and no sudden loss" (pages.faults == []),
    .sample "Two presses sell all crops" ((pages.quickest (pages.start "shop") ["sell all"]).any (·.length ≤ 2)),
    .sample "The bag holds the things of a full day" (bag.occupancy fullDay).isOk]⟩,
  ⟨18,"Signals",[``signals,``style,``music,``stepSounds],[
    .sample "Each sound has a picture" (signals.all fun s => s.2.contains .picture),
    .sample "Dry, watered, ripe and green stay apart in each kind of vision" (style.confused [("dry","wet"),("ripe","green")] 20).isEmpty,
    .sample "Exactly one theme plays at each hour" (year.uneven? (music.map (·.2)) wake bedtime == none),
    .sample "Each ground has its own step sound" (grounds.all fun g => (stepSounds.lookup g.2).isSome && (stepSounds.map (·.2)).eraseDups.length == stepSounds.length)]⟩,
  ⟨19,"First session",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The first session lasts 21 minutes at most" (flow.seconds ≤ 1260)]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (crops,tools,neighbors.map (·.name),lamps)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def wish : Brief.Basis := .assumed "The designer chose this number. Test it with players."
def feelings : List String := ["Knows what a day holds.","Is glad about rain.","Compares seeds and does not follow one list.","Feels the garden become lighter.","Never feels poor for long.","Finds a use for each machine.",
  "Holds the breath during a bite.","Finds each house without a map after three days.","Expects neighbors at their places.","Remembers what a neighbor loves.","Wants to hear the next line.","Looks forward to the next lamp.",
  "Goes to bed curious.","Makes the house an own place.","Always sees the own figure.","Never blames the controls for a wrong tile.","Finishes the evening board in a few seconds.","Understands the field at a glance.","Sleeps for the first time with a plan."]
def aims : List (Brief.Aim Nat) := brief.map fun row =>
  ⟨row.key,feelings.getD (row.key-1) "",row.sampleLabels.map fun l => .limit l (if [2,4,5,7,10,12].contains row.key then fit else wish),if row.key == 19 then flow.gaps else []⟩
def topics : List Brief.MapTopic := ⟨"Village",[``Blockout]⟩ :: Brief.VillageTopic.days ++ Brief.VillageTopic.people ++ Brief.VillageTopic.collection ++ Brief.VillageTopic.home ++ Brief.VillageTopic.fishing ++ Brief.MapTopic.direction
def answers : List (String × List Nat) := [("Village",[8,15]),("Calendar and weather",[1,2]),("Length of a day",[1]),("Energy and work of a day",[4]),("Crops and animals",[3,6]),("Last day for a seed",[3]),("No best choice",[3,6]),("Tools and payback",[4]),
  ("Money through the year",[5]),("No way to get stuck",[5]),("Timetable of people",[9]),("Open hours",[9]),("Friendship and gifts",[10]),("Lines of talk",[11]),("Festivals",[1,9]),("Sources and earliest days",[12]),("Missed things come back",[12]),
  ("Pace of new things",[13]),("Furniture and buildings",[14]),("Free way to each piece",[14]),("Fishing",[7]),("Kinds of players",[7]),("Flow of play",[19])]

/-- A lamp asks for a thing without a source. -/
def pearlLamps : List (String × List String) := lamps ++ [("Lamp of Pearls",["pearl"])]
/-- The tool lies under the thumb that moves the player. -/
def cramped : Grasp Act := {pad with keys := pad.keys.map fun k => if k.act == .tool then {k with finger := "left thumb"} else k}
def dearTools : List (String × List Nat) := [("coop",[9000])]
/-- A player who never goes home. -/
def wanderer : List Evening := let r := life 1; r.live (r.errands fun s => (errands steady 0 s).filter fun x => x.1 != "" && x.1 != "cottage") (r.begin_ firstStore "cottage") 5
def broken : List (String × Bool) := [
  Brief.fails "Each kind of player sleeps at home on each day" (wanderer.all (·.place == "cottage")),
  Brief.fails "On average, each tool pays its price back within the first year" (0 < toolGain "coop" dearTools 3),
  Brief.fails "The steady player ends each season inside the limits in nine of ten years" (rich careless 3),
  Brief.fails "Each kind of day has a second fish" ((year.kinds (fishes.map (·.when_))).all fun (d,s) => ((fishes.take 3).drop 1).any (·.when_.on year d s)),
  Brief.fails "No line comes back within three days" ((Chatter.echo? (({pool (linesOf "Osk Vane") with apart := 0,rule := .chance}).run (visits fresh))).all (4 ≤ ·)),
  Brief.fails "Without fish the same player stays without shells" ((broke 2).length == 96),
  Brief.fails "Each thing of the lamps exists in the first year" (pearlLamps.all fun (_,l) => l.all fun t => (earliest t).any (· < 96)),
  Brief.fails "A missed thing comes back within a year and eight days" (pearlLamps.all fun (_,l) => l.all fun t => (year.longestWait? sources t 40 1 5).any (· ≤ 104)),
  Brief.fails "The first day has energy for six tiles and three fights with a fish" (firstDay 20 == []),
  Brief.fails "No two actions of one moment need the same finger" (cramped.faults moments_).isEmpty]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 19) rows
  guardBriefSamples rows ``brief (broken := broken)
  guardBriefMap rows topics answers
  guardBriefFlow aims 19 flow
  guardBriefAims rows aims version (admitted := List.range' 1 19)
end GamelibTest.OsierBank
