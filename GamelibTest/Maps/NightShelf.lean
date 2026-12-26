import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Space.Blockout.Crew.Bound
import Gamelib.Space.Blockout.Crew.Compare
import Gamelib.Space.Blockout.Crew.Timing

/-!
# Night Shelf | Five side-view levels for two to four toys

Wind-up toys leave a shop at night before the new owner sells them. All toys must stand at the exit at the same time. The toys are equal and can do
little alone. They hold doors open for each other, stand on each other and push together.

Two players begin. A third toy joins for the fourth level and a fourth one for the last level.

Lengths are meters. The first axis points along the way through the level and the third one up. Each toy stays in one plane.
-/
namespace GamelibTest.NightShelf
open Gamelib Blockout Blockout.Crew Gamelib.DesignDoc

/-- A toy is one meter high and jumps a little higher than that. So it can climb onto another toy. -/
def toy : Runner := {height := 1, speed := 5}

/-! ## Parts of a level -/

/-- A box from its ends along the way and its heights. It is wider than a toy. -/
def block (name : String) (x0 x1 z0 z1 : Float) : Solid := .slab name x0 x1 (-1.5) 1.5 z0 z1
def shell (long : Float) : List Solid := [block "west wall" (-3) (-2) (-1) 9,block "east wall" long (long+1) (-1) 9,block "roof" (-3) (long+1) 9 10]
def key (x z : Float) : Solid := {Solid.box "key" ⟨x,0,z+0.5⟩ ⟨0.5,0.5,0.5⟩ with kind := .item}
def crew (count : Nat) (long finish : Float) (solids : List Solid) (takes : List String := ["key"]) : Crew := {
  level := {solids := (shell long ++ solids).toArray}
  mates := (["Bolt","Tin","Pip","Wren"].take count).zipIdx.map fun (name,i) => {name,start := ⟨i.toFloat*0.8-0.6,0,0⟩,body := toy}
  finish := ⟨⟨finish,0,0.6⟩,⟨4.4,2,1.6⟩⟩, takes, side := true, firm := true}
def start : Spot := {name := "start", zone := ⟨⟨0.5,0,0.3⟩,⟨4.4,2,0.8⟩⟩}

/-! ## Level 1. One toy holds the door open, and the other one brings the key. -/

def counter (count : Nat := 2) : Crew := crew count 16 13.6 [block "floor" (-2) 5 (-1) 0,block "plate" 5 6.4 (-1) 0,block "floor 2" 6.4 16 (-1) 0,
  {block "door" 8.6 9 0 9 with pressed := ["plate"], needs := ["key"]},key 10.4 0]
def counterQuest : Quest := {states := 800, spots := [start,.near "plate" ⟨5.7,0,0⟩ 0.6,.near "key" ⟨10.4,0,0⟩ 0.5 (item := "key")]}

/-! ## Level 2. The key lies higher than one toy can jump. -/

def shelf (count : Nat := 2) (high : Float := 2) : Crew := crew count 16 13 [block "floor" (-2) 16 (-1) 0,block "shelf" 5 8 (high-0.4) high,key 7 high,
  {block "door" 9.6 10 0 9 with needs := ["key"]}]
def shelfQuest : Quest := {states := 800, spots := [start,.near "foot" ⟨4.3,0,0⟩ 0.3,.near "shelf" ⟨6.3,0,2⟩ 1.3 (item := "key")]}

/-! ## Level 3. A toolbox of 450 kilograms must lie on the plate. -/

/-- The box stands at the start of a mat that rolls back very slowly. This is the brake: one toy that runs against the box again and again moves it a little, and the mat brings
it back. Two toys push faster than the mat. Without the brake (`mat := 0`) one toy brings the box to the slot in less than two minutes.

In the first draft the plate lay level with the floor and a book stopped the box. A toy could run past the box and then push it back. Now a low board keeps the toys behind
the box, and the plate lies in a slot. -/
def toolbox (count : Nat := 2) (kilos : Float := 450) (draft : Bool := false) (mat : Float := 0.1) : Crew := crew count 22 18.6 ([block "floor" (-2) 4.6 (-1) 0,
  {block "mat" 4.6 9 (-1) 0 with belt := ⟨-mat,0,0⟩},
  block "floor 2" 11 22 (-1) 0,{Solid.box "toolbox" ⟨4.6,0,0.6⟩ ⟨1.2,1.2,1.2⟩ with drive := .free kilos 1000},
  {block "door" 14.6 15 0 9 with pressed := ["plate"]}] ++
  (if draft then [block "plate" 9 11 (-1) 0,block "book" 11 12 0 1] else [block "plate" 9 11 (-1) (-0.5),block "board" 3.6 8.8 2 2.4])) []
def onPlate : Zone := ⟨⟨10,0,0.4⟩,⟨1.9,2,1.6⟩⟩
def toolboxQuest : Quest := {states := 800, groups := [["Bolt","Tin"]], spots := [start,{name := "toolbox on plate", zone := onPlate, solid := "toolbox"},
  {name := "plate", zone := ⟨⟨10,0,-0.2⟩,⟨1.6,2,0.8⟩⟩}]}

/-! ## Level 4. Three toys build a tower. -/

/-- With the stool next to the ledge, two toys are enough. The place of the stool makes the third toy necessary. -/
def tower (count : Nat := 3) (stool : Float := 2) : Crew := crew count 20 17 [block "floor" (-2) 20 (-1) 0,block "stool" stool (stool+1.2) 0 1,
  block "ledge" 9 12 2.6 3,key 11 3,{block "door" 13.6 14 0 9 with needs := ["key"]}]
def towerQuest (stool : Float := 2) : Quest := {states := 1000, spots := [start,.near "beside" ⟨stool+1.7,0,0⟩ 0.3 0.4,.near "stool" ⟨stool+0.6,0,1⟩ 0.6 0.4,
  .near "first head" ⟨stool+1.75,0,1⟩ 0.5 0.4,.near "second head" ⟨stool+1.7,0,2⟩ 0.7 0.4,.near "foot" ⟨8.4,0,0⟩ 0.3 0.4,
  .near "ledge" ⟨10.4,0,3⟩ 1.3 (item := "key"),.near "back" ⟨18.6,0,0⟩ 0.5 0.4]}

/-! ## Level 5. Four toys, three plates and one of them on a shelf. -/

/-- Three toys must press while the fourth one passes. The first draft had two plates and a key on a shelf behind the door. The searches found no way for three toys, but
`Crew.bound` did not agree. One toy can stand in the doorway, and then the door stays open for the others. -/
def closing (count : Nat := 4) : Crew := crew count 22 19.6 [block "floor" (-2) 3.4 (-1) 0,block "plate A" 3.4 4.8 (-1) 0,block "floor 2" 4.8 6.6 (-1) 0,
  block "plate B" 6.6 8 (-1) 0,block "floor 3" 8 22 (-1) 0,block "plate C" 10 12.2 1.6 2,
  {block "shutter" 13.4 13.8 0 9 with pressed := ["plate A","plate B","plate C"], needs := ["key"]},key 15.2 0,{block "door" 16.6 17 0 9 with needs := ["key"]}]
def closingQuest : Quest := {states := 800, spots := [start,.near "plate A" ⟨4.1,0,0⟩ 0.6,.near "plate B" ⟨7.3,0,0⟩ 0.6,
  .near "foot" ⟨9.3,0,0⟩ 0.3,.near "plate C" ⟨11.1,0,2⟩ 1.1,.near "key" ⟨15.2,0,0⟩ 0.5 (item := "key")]}
/-- The first draft with two plates. -/
def closingDraft (count : Nat := 3) : Crew := crew count 26 23 [block "floor" (-2) 3.4 (-1) 0,block "plate A" 3.4 4.8 (-1) 0,block "floor 2" 4.8 6.6 (-1) 0,
  block "plate B" 6.6 8 (-1) 0,block "floor 3" 8 26 (-1) 0,{block "shutter" 10 10.4 0 9 with pressed := ["plate A","plate B"], needs := ["key"]},
  block "shelf" 13.4 16.4 1.6 2,key 15.4 2,{block "door" 18 18.4 0 9 with needs := ["key"]}]
def draftQuest : Quest := {states := 800, spots := [start,.near "plate A" ⟨4.1,0,0⟩ 0.6,.near "plate B" ⟨7.3,0,0⟩ 0.6,.near "before the doorway" ⟨9.8,0,0⟩ 0.12,
  .near "doorway" ⟨10.5,0,0⟩ 0.2,.near "foot" ⟨12.7,0,0⟩ 0.3 (item := "key"),.near "shelf" ⟨14.7,0,2⟩ 1.3 (item := "key")]}
/-- Three toys pass one after the other, and each one holds the door for the next one. -/
def doorwayPlan : List Order := [.go ["Bolt"] "plate A",.go ["Tin"] "plate B",.go ["Pip"] "doorway",.go ["Bolt"] "before the doorway",.go ["Pip"] "foot",
  .go ["Bolt"] "doorway",.go ["Tin"] "before the doorway",.go ["Bolt"] "shelf",.go ["Bolt"] "finish",.go ["Pip"] "finish",.go ["Tin"] "finish"]

/-! ## Solutions of the designer. The physics decides whether they work. -/

structure Night where
  name : String
  count : Nat
  crew : Nat → Crew
  quest : Quest
  plan : List Order
def nights : List Night := [
  ⟨"counter",2,(counter ·),counterQuest,[.go ["Tin"] "plate",.go ["Bolt"] "key",.go ["Bolt"] "finish",.go ["Tin"] "finish"]⟩,
  ⟨"shelf",2,(shelf ·),shelfQuest,[.go ["Tin"] "foot",.go ["Bolt"] "shelf",.go ["Bolt"] "finish",.go ["Tin"] "finish"]⟩,
  ⟨"toolbox",2,(toolbox ·),toolboxQuest,[.go ["Bolt","Tin"] "toolbox on plate",.go ["Tin"] "finish",.go ["Bolt"] "finish"]⟩,
  ⟨"tower",3,(tower ·),towerQuest,[.go ["Bolt"] "beside",.go ["Tin"] "first head",.go ["Pip"] "stool",.go ["Pip"] "second head",.go ["Bolt"] "foot",
    .go ["Pip"] "ledge",.go ["Pip"] "back",.go ["Tin"] "finish",.go ["Bolt"] "finish"]⟩,
  ⟨"closing",4,(closing ·),closingQuest,[.go ["Bolt"] "plate A",.go ["Tin"] "plate B",.go ["Pip"] "foot",.go ["Wren"] "plate C",.go ["Pip"] "key",
    .go ["Pip"] "finish",.go ["Wren"] "finish",.go ["Tin"] "finish",.go ["Bolt"] "finish"]⟩]
def Night.solution (n : Night) (spare : Float := 0.2) : Option (Stage × List Leg) :=
  let c := n.crew n.count
  (solve? c n.quest n.plan).map fun legs => let s := c.stage n.quest.seconds; (s,s.tighten legs spare)
/-- A replay of each solution in which the toys act at the same time. -/
def solutions : List (Option (Stage × List Leg)) := nights.map (·.solution)
def takes : List (Option Take) := solutions.map fun o => o.map fun (s,l) => s.replay l
/-- With one toy less the bound still allows a way. The bound covers every input, but not the slow creeping of the toolbox. -/
def Night.loose (n : Night) : Bool := (n.crew (n.count-1)).bound != .impossible
/-- Three toys solve the first draft of the last level, and the bound does not deny it. -/
def draftOpen : Bool := closingDraft.bound != .impossible && (solve? closingDraft draftQuest doorwayPlan).isSome
/-- No toy only watches: each of them acts for `acts` seconds, and nobody waits longer than `waits` seconds. -/
def shared (acts waits : Float) (t : Take) : Bool := t.won && t.shares.all fun s => acts ≤ s.acts && s.longest ≤ waits
/-- Each walk of the solution can begin `late` seconds late, and the others do not wait for it. -/
def patient (late : Float) (o : Option (Stage × List Leg)) : Bool := o.any fun (s,l) => (s.slack l late late).all (late ≤ ·.2)

/-- The greatest way in meters that one toy moves the toolbox with runs against it. The way to the slot is five meters. The search does not try such long runs. -/
def alone (mat : Float := 0.1) (seconds : Float := 300) : Float := (((toolbox 1 450 false mat).stage (seconds+1)).creep ["Bolt"] "toolbox" ⟨1,0,0⟩ seconds).1

/-! ## The exact maps of three levels -/

inductive Place where | shop | plate | plateB | shelf | doorway | beyond | exit deriving Repr, BEq, DecidableEq, Hashable
abbrev Map := AreaMap.Crew Place String
abbrev Way := AreaMap.Crew.Way Place String
def both (a b : Place) (needs : List String := []) (helps : List (AreaMap.Crew.Guard Place) := []) : List Way :=
  [{src := a, dst := b, needs, helps},{src := b, dst := a, needs, helps}]
/-- The key lies behind the door, so the first toy there takes it. -/
def counterMap : Map := {
  places := [.shop,.plate,.exit]
  ways := both .shop .plate ++ both .shop .exit ["key"] ++ both .plate .exit ["key"] ++
    [{src := .shop, dst := .exit, helps := [{place := .plate}], sets := ["key"]},{src := .plate, dst := .exit, helps := [{place := .plate}], sets := ["key"]}]}
def toolboxMap (together : Nat := 2) : Map := {
  places := [.shop,.exit], ways := [{src := .shop, dst := .shop, together, sets := ["box"]}] ++ both .shop .exit ["box"]}
/-- A toy on the shelf needs no more help. Somebody in the doorway lets the next one in without the plates. -/
def closingMap : Map := {
  places := [.shop,.plate,.plateB,.shelf,.doorway,.beyond,.exit]
  ways := both .shop .plate ++ both .shop .plateB ++ both .plate .plateB ++ [{src := .shop, dst := .shelf, helps := [{place := .shop}]}] ++
    ([Place.shop,.plate,.plateB].map fun p => {src := .shelf, dst := p}) ++
    ([Place.shop,.plate,.plateB,.shelf,.beyond].flatMap fun p => [{src := p, dst := .doorway, needs := ["key"]},{src := p, dst := .doorway, helps := [{place := .doorway}]},
      {src := p, dst := .doorway, helps := [{place := .plate},{place := .plateB},{place := .shelf}]}]) ++
    [{src := .doorway, dst := .shop},{src := .doorway, dst := .beyond},{src := .beyond, dst := .beyond, sets := ["key"]}] ++ both .beyond .exit ["key"]}
def span (p : Place) (a b : Float) : Place × Zone := (p,⟨⟨(a+b)/2,0,3⟩,⟨b-a,4,12⟩⟩)
def chart (name : String) (m : Map) (r : Crew.Reading Place String) : List (Night × Map × Crew.Reading Place String) :=
  (nights.filter (·.name == name)).map (·,m,r)
def charts : List (Night × Map × Crew.Reading Place String) :=
  chart "counter" counterMap {rooms := [span .plate 4.8 6.6,span .shop (-3) 9,span .exit 9 17], facts := [("key",.gone "key")]} ++
  chart "toolbox" toolboxMap {rooms := [span .shop (-3) 14.8,span .exit 14.8 23], facts := [("box",.at_ "toolbox" onPlate)]} ++
  chart "closing" closingMap {
    rooms := [(.shelf,⟨⟨11.1,0,4⟩,⟨3.1,4,4.4⟩⟩),span .plate 3.2 5,span .plateB 6.4 8.2,span .shop (-3) 13.6,
      span .beyond 13.6 16.8,span .exit 16.8 23]
    facts := [("key",.gone "key")]}
def party (count : Nat) : List (Nat × Place) := (List.range count).map (·,.shop)
def home (p : AreaMap.Crew.Party Place String) : Bool := p.at_.all (·.2 == .exit)
/-- The whole crew finishes after every sequence of moves on the map, and one toy less never finishes. -/
def Map.exact (m : Map) (count : Nat) : Bool := m.issues (party count) == [] && (m.softlock (party count) home 30 matches .safe _) &&
  m.walkthrough (party (count-1)) home 30 matches .unreachable
/-- No walk that the search finds in the level leaves the map, and from each found state everybody can still finish. -/
def agrees (n : Night) (m : Map) (r : Crew.Reading Place String) : Bool :=
  -- Coarse cells and short walks are enough here, because every place is near.
  let q := {n.quest with states := 80, cell := 2}
  let s := (n.crew n.count).stage q.seconds
  let a := s.explore q
  let g := s.compare a r m (party n.count) [List.range n.count] 6
  !a.wins.isEmpty && a.dead.isEmpty && !a.cut && g.outside.isEmpty && g.beyond.isEmpty
/-- The draft of the third level has states from which the search finds no way to the exit. -/
def draftStuck (draft : Bool := true) : Bool :=
  let a := ((toolbox 2 450 draft).stage).explore {toolboxQuest with states := 300}
  !a.wins.isEmpty && !a.dead.isEmpty

/-! ## One toy alone. These two answers use other limits than `Crew.bound`. They cover hits too. -/

/-- One toy never gets onto the ledge of the fourth level. -/
def ledgeShut (level : Crew := tower) (high : Float := 3) : Option Barrier := (level.alone "Bolt" ⟨⟨10.5,0,high+0.7⟩,⟨3,2,1.4⟩⟩).map fun t =>
  (t.shut ["door"]).bars {low := ⟨-3,0,-1.2⟩, high := ⟨15,0,4.5⟩, drop := 1, cell := 1/4}
/-- One toy never gets past a shut door. The door of the first level opens for a toy on the plate, but this toy is not at the door. -/
def doorShut (names : List String := ["door"]) : Option Barrier := (counter.alone "Bolt" ⟨⟨12.5,0,2⟩,⟨6,2,4⟩⟩).map fun t =>
  (t.shut names).bars {low := ⟨-4,0,-3⟩, high := ⟨18,0,11⟩, drop := 1, cell := 1/4}

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

/-- The replay knows the answer. New players talk and try first, so the times may be much longer. -/
def flow : Flow := {slack := 15, quiet := 75, push := 120, beats := [
  {name := "Lights out", seconds := 20, role := .story, strain := 1, reward := "the first wind", story := "The shop closes for good, and the toys want to stay together.",
    art := ["shop at night","key that winds a toy","rain on the window"]},
  {name := "Counter", seconds := 45, role := .teach, skill := "hold a door for a friend", strain := 2, reward := "a brass key", art := ["plate click","brass key"]},
  {name := "Shelf", seconds := 50, role := .teach, skill := "stand on a friend", strain := 3, reward := "a brass key", art := ["tin on tin","glass shelf"]},
  {name := "Music box", seconds := 20, role := .rest, strain := 1, reward := "a song", story := "The music box plays the song of the old owner.", art := ["music box"]},
  {name := "Toolbox", seconds := 60, role := .teach, skill := "push together", strain := 4, reward := "an open door", art := ["heavy scrape","slot thud"]},
  {name := "Third toy", seconds := 20, role := .story, strain := 2, reward := "Pip joins", story := "Pip was sold and came back.", art := ["paper bag","squeak"]},
  {name := "Tower", seconds := 75, role := .twist, skill := "stand on a friend", strain := 6, reward := "the ledge", art := ["wobble","high window"]},
  {name := "Window seat", seconds := 20, role := .rest, strain := 2, reward := "a view of the street", art := ["street lamp","wind"]},
  {name := "Closing time", seconds := 90, role := .test, skill := "hold a door for a friend", strain := 7, reward := "the street",
    story := "Four toys walk to the house of the old owner.", art := ["shutter","dawn"]}]}
/-- The times of the replays, written down once, because the replays take long. A sample compares them with `takes`. -/
def best : List Float := [4.65,4.425,6.35,7.35,10.375]
def asStored : Bool := (takes.zip best).all fun (t,b) => t.any fun t => (t.seconds-b).abs < 0.01
def measures : List Flow.Measure := (best.zip ["Counter","Shelf","Toolbox","Tower","Closing time"]).map fun (t,beat) => {beat, best := some t}

def brief : List (Brief Nat) := [
  ⟨1,"Levels",[``counter,``shelf,``toolbox,``tower,``closing],[
    .sample "The solids, the players and the searches are valid"
      (nights.all fun n => (n.crew n.count).issues == [] && n.quest.issues (n.crew n.count) == [])]⟩,
  ⟨2,"Toy",[``toy,``crew],[
    .sample "A toy jumps onto another toy and not onto two" (toy.height*18*2 < toy.jump*toy.jump && toy.jump*toy.jump < 2*toy.height*18*2),
    .review "Measure the jump and the push in the engine. Then correct the numbers."]⟩,
  ⟨3,"Solutions",[``nights],[
    .sample "The plan of each level brings all toys to the exit" (nights.all fun n => (solve? (n.crew n.count) n.quest n.plan).isSome),
    .review "Watch two new players. Write down each solution that is not in the plan."]⟩,
  ⟨4,"Every toy is needed",[``Night.loose,``ledgeShut,``doorShut],[
    .sample "The bound leaves no way with one toy less" (nights.all (!·.loose)),
    .sample "Three toys pass the door with two plates of the first draft" draftOpen,
    .sample "One toy never reaches the ledge and never passes the first door" (ledgeShut == some .proved && doorShut == some .proved),
    .sample "Two toys solve the fourth level if the stool is near the ledge" (solvable (tower 2 6) (towerQuest 6)),
    .sample "One toy solves the third level with a toolbox of 200 kilograms" (solvable (toolbox 1 200) (toolboxQuest.over (toolbox 1 200))),
    .sample "One toy moves the toolbox less than half a meter in five minutes" (alone < 1/2),
    .sample "Without the mat one toy brings the toolbox to the slot in two minutes" (5 < alone 0 120),
    .review "Watch whether players see that the mat brings the toolbox back."]⟩,
  ⟨5,"Exact maps",[``counterMap,``toolboxMap,``closingMap],[
    .sample "On each map the crew always can finish, and one toy less never finishes" (charts.all fun (n,m,_) => Map.exact m n.count)]⟩,
  ⟨6,"Dead ends",[``charts],[
    .sample "The found walks fit the maps and leave a way to the exit" (charts.all fun (n,m,r) => agrees n m r),
    .sample "The first draft of the toolbox has dead ends" draftStuck]⟩,
  ⟨7,"Waiting",[``nights],[
    .sample "Each toy acts for two seconds and waits at most three seconds in one piece" (asStored && takes.all (·.any (shared 2 3))),
    .review "Ask the player who stands on the plate what this player did in the meantime."]⟩,
  ⟨8,"Timing",[``nights],[
    .sample "Each walk of a solution can begin 0.2 seconds late" (solutions.all (patient 0.2))]⟩,
  ⟨9,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No group has played these levels yet, so no aim is confirmed. -/

def version : String := Brief.version (counter,shelf,toolbox,tower,closing)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the whole level and points at the key.",[],[]⟩,
  ⟨2,"Knows after one minute what a toy can climb.",[
    .limit "A toy jumps onto another toy and not onto two" (.derived [``toy] "A friend must be a step, and a tower must need a third toy.")],[]⟩,
  ⟨3,"Laughs when the first try fails.",[.limit "The plan of each level brings all toys to the exit" (.derived [``nights] "Each level needs an end.")],[]⟩,
  ⟨4,"Calls for the friend and not for a hint.",[
    .limit "The bound leaves no way with one toy less" (.derived [``nights] "A toy that nobody needs has nothing to do."),
    .limit "Three toys pass the door with two plates of the first draft" .seen,
    .limit "One toy never reaches the ledge and never passes the first door" (.derived [``tower,``counter] "The first idea is to go alone."),
    .limit "Two toys solve the fourth level if the stool is near the ledge" .seen,
    .limit "One toy solves the third level with a toolbox of 200 kilograms" .seen,
    .limit "One toy moves the toolbox less than half a meter in five minutes" (.derived [``toolbox] "Patience must not replace the friend."),
    .limit "Without the mat one toy brings the toolbox to the slot in two minutes" .seen],[]⟩,
  ⟨5,"Trusts that the level is fair.",[
    .limit "On each map the crew always can finish, and one toy less never finishes" (.derived [``charts] "Nobody must restart because of a friend.")],[]⟩,
  ⟨6,"Tries a silly idea without fear.",[
    .limit "The found walks fit the maps and leave a way to the exit" (.derived [``charts] "A silly idea must stay repairable."),
    .limit "The first draft of the toolbox has dead ends" .seen],[]⟩,
  ⟨7,"Never feels like a doorstop.",[
    .limit "Each toy acts for two seconds and waits at most three seconds in one piece" .seen],[]⟩,
  ⟨8,"Counts to three together and does not need a stopwatch.",[
    .limit "Each walk of a solution can begin 0.2 seconds late" .seen],[]⟩,
  ⟨9,"Breathes before each new idea.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 9) rows
  -- A search takes seconds, so these samples get a broken version of the design and no random changes.
  guardBriefSamples rows ``brief (tries := 200) (tools := [``span,``party,``home,``measures]) (broken := [
    ("The plan of each level brings all toys to the exit",(solve? (toolbox 2 700) toolboxQuest [.go ["Bolt","Tin"] "toolbox on plate"]).isSome),
    ("The bound leaves no way with one toy less",(toolbox 1 200).bound == .impossible),
    ("Three toys pass the door with two plates of the first draft",(closing 3).bound != .impossible),
    ("One toy never reaches the ledge and never passes the first door",doorShut [] == some .proved),
    ("Two toys solve the fourth level if the stool is near the ledge",solvable (tower 1 6) (towerQuest 6)),
    ("One toy solves the third level with a toolbox of 200 kilograms",solvable (toolbox 1) (toolboxQuest.over (toolbox 1))),
    ("One toy moves the toolbox less than half a meter in five minutes",alone 0 60 < 1/2),
    ("Without the mat one toy brings the toolbox to the slot in two minutes",5 < alone 0.1 120),
    ("The found walks fit the maps and leave a way to the exit",(charts.take 1).all fun (n,m,r) => agrees n {m with ways := m.ways.drop 2} r),
    -- The full crew counts as one toy too many, so one toy less finishes.
    ("On each map the crew always can finish, and one toy less never finishes",(charts.take 1).all fun (n,m,_) => Map.exact m (n.count+1)),
    ("The first draft of the toolbox has dead ends",draftStuck false),
    ("Each toy acts for two seconds and waits at most three seconds in one piece",(takes.drop 4).all (·.any (shared 2 1))),
    ("Each walk of a solution can begin 0.2 seconds late",(nights.drop 3).all fun n => patient 0.2 (n.solution 0))])
  guardBriefTopics rows (Brief.MapTopic.together ++ Brief.MapTopic.direction) [("Level and players",[1]),("Player body",[2]),("Complete solution",[3]),
    ("Fewer players",[4]),("Exact map",[5]),("Dead ends",[6]),("Waiting",[7]),("Timing",[8]),("Flow of play",[9])]
  guardBriefFlow aims 9 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 9)
end GamelibTest.NightShelf
