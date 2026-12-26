import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Lantern Raft | One to four cooks feed a river festival

A raft with a kitchen drifts down a river. At each of five stops the cooks serve the boats with lanterns. The raft changes its shape between the
stops. Each stop teaches at most two new things.

Lengths are meters and times of the kitchen are ticks of a twentieth of a second. The counters are solids with a side of one meter. The cooks of the simulation follow
simple rules, see the whole kitchen and never talk. So the scores compare kitchens and teams of the simulation. They do not predict real cooks.
-/
namespace GamelibTest.LanternRaft
open Gamelib Blockout Workshop Gamelib.DesignDoc

/-! ## Recipes -/

def cut (x : String) : Step := {name := "cut " ++ x,at_ := "board",inputs := [(x,1)],output := "cut " ++ x,work := 40}
/-- The pots of the first two stops keep the food warm without an end. Later food burns. -/
def boil (dish : String) (inputs : List (String × Nat)) (burns : Bool := true) : Step :=
  {name := "boil " ++ dish,at_ := "pot",inputs,output := dish,alone := 200,spoils := if burns then some 240 else none,vessel := some "bowl"}
def fry : Step := {name := "fry crab",at_ := "pan",inputs := [("crab",1)],output := "fried crab",alone := 140,spoils := some 200}
def fill : Step := {name := "fill bun",at_ := "counter",inputs := [("bowl",1),("bun",1),("fried crab",1),("cut kelp",1)],output := "crab bun"}
def wash : Step := {name := "wash",at_ := "sink",inputs := [("dirty bowl",1)],output := "bowl",work := 50}
def broth (burns : Bool := true) : Step := boil "kelp broth" [("cut kelp",3)] burns
def stew (burns : Bool := true) : Step := boil "root stew" [("cut root",2),("cut kelp",1)] burns
/-- `patience` counts seconds. -/
def order (item : String) (price patience : Nat) (back : String := "dirty bowl") : Dish :=
  {item,price,tip := price/3,patience := patience*20,returns := some back}
/-- More cooks get more orders. -/
def tide (cooks : Nat) : Stream := {every := [450,300,240,200].getD (cooks-1) 200,least := cooks+1,most := 6,fine := 5}

/-! ## Rooms -/

structure Fix where
  name : String
  use : Use
  x : Float
  y : Float
def counter (name : String) (x y : Float) : Solid := .box name ⟨x,y,0.65⟩ ⟨1,1,1.3⟩
/-- A room with cells from zero to `w` and to `h`. Casks fill the edge where nothing else stands at the start. -/
def room (w h : Nat) (fixes : List Fix) (more : List Solid) : List Solid :=
  let edge := ((List.range (w+3)).flatMap fun i => [(i.toFloat-1,-1.0),(i.toFloat-1,h.toFloat+1)]) ++
    (List.range (h+1)).flatMap fun i => [(-1.0,i.toFloat),(w.toFloat+1,i.toFloat)]
  .box "deck" ⟨w.toFloat/2,h.toFloat/2,-0.5⟩ ⟨w.toFloat+3,h.toFloat+3,1⟩ :: fixes.map (fun f => counter f.name f.x f.y) ++ more ++
    ((edge.filter fun (x,y) => !fixes.any (fun f => f.x == x && f.y == y) && !more.any fun s => (s.shape.gap (s.start.toLocal ⟨x,y,0.65⟩)).1 ≤ 0).zipIdx.map fun ((x,y),i) => counter s!"cask {i}" x y)
structure Kitchen where
  name : String
  place : Workplace
  shop : Workshop
  deriving Inhabited
def Kitchen.engine (k : Kitchen) : Engine := k.shop.engine
def kitchen (name : String) (cooks w h : Nat) (fixes : List Fix) (steps : List Step) (dishes : List Dish) (seconds : Nat := 180)
    (more : List Solid := []) : Kitchen :=
  let place : Workplace := {
    level := {solids := (room w h fixes more).toArray,runner := {speed := 4}},stations := fixes.map (fun f => ⟨f.name,f.use⟩)
    starts := [⟨1,2,0⟩,⟨w.toFloat-1,2,0⟩,⟨1,3,0⟩,⟨w.toFloat-1,3,0⟩]}
  {name,place,shop := place.fit {stations := [],steps,dishes,stream := tide cooks,layout := {},starts := [],time := 20*seconds}}

/-! ## Stops. The first draft of some kitchens stays as a test of the checks. -/

/-- The three boards stand free, so two cooks reach each of them from two sides. -/
def shallowsWith (boards : List Fix) (cooks : Nat) : Kitchen := kitchen "Shallows" cooks 6 3 ([
    ⟨"kelp",.crate "kelp",0,4⟩,⟨"pot A",.bench "pot",4,4⟩,⟨"pot B",.bench "pot",6,4⟩,⟨"bowls",.stack "bowl" 4,7,2⟩,⟨"hatch",.hatch,7,0⟩,
    ⟨"bin",.bin,-1,2⟩,⟨"shelf A",.shelf,2,-1⟩,⟨"shelf B",.shelf,4,-1⟩] ++ boards)
  [cut "kelp",broth false] [order "kelp broth" 20 70 "bowl"] 150
def shallows := shallowsWith [⟨"board A",.bench "board",2,1⟩,⟨"board B",.bench "board",4,1⟩,⟨"board C",.bench "board",3,1⟩]
/-- Two boards at the edge. Only one cook can stand at each of them. -/
def shallowsDraft := shallowsWith [⟨"board A",.bench "board",2,4⟩,⟨"board B",.bench "board",3,4⟩]

/-- A long island. The northern aisle is `aisle` meters wide and the southern one has one meter. -/
def bendWith (aisle : Nat) (cooks : Nat) : Kitchen :=
  let north := aisle.toFloat+2
  kitchen "Reed Bend" cooks 8 (aisle+1) [
    ⟨"kelp",.crate "kelp",0,north⟩,⟨"root",.crate "root",0,-1⟩,⟨"board A",.bench "board",1,1⟩,⟨"board B",.bench "board",2,1⟩,⟨"board C",.bench "board",3,1⟩,
    ⟨"pot A",.bench "pot",5,1⟩,⟨"pot B",.bench "pot",6,1⟩,⟨"shelf A",.shelf,4,1⟩,⟨"shelf B",.shelf,4,north⟩,⟨"shelf C",.shelf,4,-1⟩,
    ⟨"bowls",.stack "bowl" 3,7,-1⟩,⟨"sink",.bench "sink",7,north⟩,⟨"dirty",.stack "dirty bowl" 0,8,north⟩,⟨"hatch",.hatch,9,1⟩,⟨"bin",.bin,-1,1⟩]
  [cut "kelp",cut "root",broth false,stew false,wash] [order "kelp broth" 20 75,order "root stew" 25 75]
def bend := bendWith 2

/-- A row of shelves cuts the raft. `row` lists the shelves, and an open place in it is a way. -/
def twinWith (row : List Nat) (cooks : Nat) : Kitchen := kitchen "Twin Rafts" cooks 8 5 ([
    ⟨"kelp",.crate "kelp",-1,4⟩,⟨"root",.crate "root",-1,2⟩,⟨"board A",.bench "board",1,6⟩,⟨"board B",.bench "board",2,6⟩,⟨"board C",.bench "board",2,2⟩,
    ⟨"bin",.bin,1,-1⟩,⟨"pot A",.bench "pot",6,6⟩,⟨"pot B",.bench "pot",7,6⟩,⟨"bowls",.stack "bowl" 4,9,5⟩,⟨"hatch",.hatch,9,3⟩,
    ⟨"sink",.bench "sink",9,1⟩,⟨"dirty",.stack "dirty bowl" 0,9,2⟩,⟨"shelf A",.shelf,2,1⟩,⟨"shelf B",.shelf,8,6⟩] ++
    row.map fun i => ⟨s!"pass {i}",.shelf,4,i.toFloat⟩)
  [cut "kelp",cut "root",broth,stew,wash] [order "kelp broth" 20 90,order "root stew" 25 90]
/-- A single cook gets a second way in the middle. -/
def twin (cooks : Nat) : Kitchen := twinWith (if cooks = 1 then [1,2,4,5] else [1,2,3,4,5]) cooks

def smoke (cooks : Nat) : Kitchen := kitchen "Smoke Barge" cooks 7 4 [
    ⟨"kelp",.crate "kelp",-1,3⟩,⟨"bun",.crate "bun",-1,1⟩,⟨"crab",.crate "crab",0,-1⟩,⟨"board A",.bench "board",1,5⟩,⟨"board B",.bench "board",2,5⟩,
    ⟨"pan A",.bench "pan",2,-1⟩,⟨"pan B",.bench "pan",3,-1⟩,⟨"pot A",.bench "pot",5,5⟩,⟨"pot B",.bench "pot",6,5⟩,
    ⟨"table A",.shelf,3,2⟩,⟨"table B",.shelf,4,2⟩,⟨"shelf A",.shelf,4,5⟩,⟨"shelf B",.shelf,5,-1⟩,⟨"bin",.bin,6,-1⟩,
    ⟨"bowls",.stack "bowl" 4,8,3⟩,⟨"hatch",.hatch,8,1⟩,⟨"sink",.bench "sink",8,0⟩,⟨"dirty",.stack "dirty bowl" 0,7,-1⟩]
  [cut "kelp",broth,fry,fill,wash] [order "kelp broth" 20 80,order "crab bun" 30 80]

/-- A gate of this length in the middle of a raft with a width of five meters. In each round of 40 seconds it leaves its first place after 24 seconds and is back ten
seconds later. A cook in the way is pushed to one side. -/
def gate (length middle move : Float) : Solid := {Solid.box "gate" ⟨4,middle,0.65⟩ ⟨1,length,1.3⟩ with
  drive := .path ((List.range 20).map fun i => if i < 13 then ({} : Vec) else ⟨0,move,0⟩).toArray 40}
/-- The first gate leaves a way of two meters in the south and then shuts it. For a single cook the second gate opens a way in the north or in the south. -/
def gateFor (cooks : Nat) : Solid := if cooks = 1 then gate 4 2.5 (-1) else gate 5 4 (-2)
/-- While the gate is shut, only the belt brings food to the other side. It moves one meter per second. -/
def locksWith (belt : Bool) (cooks : Nat) : Kitchen := kitchen "Lock Gates" cooks 8 4 ([
    ⟨"kelp",.crate "kelp",-1,3⟩,⟨"bun",.crate "bun",9,4⟩,⟨"crab",.crate "crab",0,5⟩,⟨"root",.crate "root",-1,4⟩,
    ⟨"board A",.bench "board",1,5⟩,⟨"board B",.bench "board",2,2⟩,⟨"shelf A",.shelf,2,-1⟩,⟨"bin",.bin,0,-1⟩,⟨"landing",.shelf,5,-1⟩,
    ⟨"pan A",.bench "pan",8,5⟩,⟨"pot A",.bench "pot",6,5⟩,⟨"pot B",.bench "pot",7,5⟩,⟨"shelf C",.shelf,9,2⟩,⟨"shelf D",.shelf,9,1⟩,
    ⟨"bowls",.stack "bowl" 4,9,3⟩,⟨"hatch",.hatch,9,0⟩,⟨"sink",.bench "sink",8,-1⟩,⟨"dirty",.stack "dirty bowl" 0,7,-1⟩] ++
    if belt then [⟨"belt",.belt "landing" 40,3,-1⟩] else [])
  [cut "kelp",cut "root",stew,fry,fill,wash] [order "root stew" 25 90,order "crab bun" 30 90] 180 [gateFor cooks]
def locks := locksWith true

def stops : List (Nat → Kitchen) := [shallows,bend,twin,smoke,locks]
def sizes : List Nat := [1,2,3,4]
def all : List Kitchen := stops.flatMap fun k => sizes.map k
def places : List Workplace := all.map (·.place)
def rafts : List Blockout := places.map (·.level)

/-! ## Teams. The numbers are ticks and percent. They are guesses. -/

def weak : Staff := {pause := 30,look := 2,stray := 15,double := 10,late := 100,early := 0,pass := none}
def usual : Staff := {pause := 12,look := 3,stray := 5,double := 4,late := 40,early := 40}
def good : Staff := {pause := 3,look := 5,early := 60,ahead := 1}
/-- The rounds of a team with this number of cooks. -/
def rounds (k : Nat → Kitchen) (c : Staff) (cooks runs : Nat) (first : Nat := 0) : List Round := (k cooks).engine.rounds {c with workers := cooks} runs first
def scores (k : Nat → Kitchen) (c : Staff) (runs : Nat) (first : Nat := 0) : List Rat := sizes.map fun n => meanScore (rounds k c n runs first)
/-- The scores for one, two and three stars, for one to four cooks. -/
def stars : List (List Stars) := [
  [[75,125,130],[135,235,270],[150,330,380],[150,375,400]],
  [[85,130,145],[135,260,305],[145,340,430],[135,360,445]],
  [[60,115,140],[75,160,225],[95,205,290],[95,230,360]],
  [[130,190,225],[185,370,445],[215,495,650],[205,545,805]],
  [[80,140,175],[105,225,285],[135,330,440],[140,395,535]]]

/-! ## Questions about the scores. The brief uses other seeds than the search for the limits. -/

def runs : Nat := 40
def first : Nat := 80000
/-- Each team gets its own star in at least half of the rounds. The third star stays rare for the usual team and very rare for the weak team. -/
def goals : List StarGoal := [⟨"weak",1,⟨1/2,1⟩⟩,⟨"usual",2,⟨1/2,1⟩⟩,⟨"good",3,⟨1/2,1⟩⟩,⟨"weak",3,⟨0,1/10⟩⟩,⟨"usual",3,⟨0,2/5⟩⟩]
def starRuns : Nat := 100
/-- The stops, teams and goals that the stars miss, or that the rounds do not decide. -/
def missed (stars : List (List Stars)) : List (String × Nat × StarGoal) :=
  (stops.zip stars).flatMap fun (k,row) => (sizes.zip row).flatMap fun (n,s) =>
    let teams := [("weak",rounds k weak n starRuns first),("usual",rounds k usual n starRuns first),("good",rounds k good n starRuns first)]
    (starMisses s teams goals).map fun (g,_) => ((k n).name,n,g)
/-- One good cook and four good cooks score less than the upper limit and at least this share of it. -/
def between (share : Rat) (stops : List (Nat → Kitchen)) : Bool := stops.all fun k => [1,4].all fun n =>
  let top : Rat := (k n).engine.bound n
  let l := rounds k good n runs first
  l.all (fun x => (x.score : Rat) ≤ top) && share*top ≤ meanScore l
/-- Sizes at which the last cook adds less than a tenth of the score of one cook. -/
def spare (k : Nat → Kitchen) (c : Staff) : List Nat := useless (scores k c runs first) (1/10)
/-- One more bench for four usual cooks: the gain as a share of the score, with the greatest one first. The benches are all benches, or the first one of each kind. -/
def gains (k : Nat → Kitchen) (whole : Bool := false) : List (String × Rat) :=
  let r := (k 4).engine
  let benches := r.shop.stations.filter fun s => s.use matches .bench _
  let names := if whole then benches.map (·.name) else ((benches.map (·.use)).eraseDups.filterMap fun u => benches.find? (·.use == u)).map (·.name)
  let base := meanScore (rounds k usual 4 runs first)
  (r.whatIf names {usual with workers := 4} runs first).map fun (n,q) => (n,q/base)
/-- The greatest share of the round that a cook of a usual team stands behind a partner. -/
def queue (k : Nat → Kitchen) : Rat := ((k 4).engine.idle (rounds k usual 4 runs first) 4).foldl (fun m x => max m x.2) 0
def ruined (k : Nat → Kitchen) (c : Staff) (n : Nat) : Rat := meanOf (rounds k c n runs first) fun x => (x.ruined.sum : Nat)
/-- The kitchen with the floor of the first second for the whole round. -/
def still (k : Nat → Kitchen) (n : Nat) : Kitchen := let k := k n; {k with shop := k.shop.still}
/-- The mean score in the first kitchen as a share of the score in the second one. -/
def ratio (a b : Nat → Kitchen) (c : Staff) (n : Nat) : Rat := meanScore (rounds a c n runs first)/meanScore (rounds b c n runs first)
/-- All starts farther to the west, but not beyond the first column of cells. -/
def west (k : Nat → Kitchen) (meters : Float := 1) (n : Nat) : Kitchen :=
  let k := k n
  let p : Workplace := {k.place with starts := k.place.starts.map fun (s : Vec) => (⟨max 0 (s.x-meters),s.y,s.z⟩ : Vec)}
  {k with place := p,shop := p.fit k.shop}
def independent (k : Nat → Kitchen) : Workshop := let w := (k 2).shop; {w with stream := {w.stream with bag := false}}
def deals : Nat := 30
def seeds : List Nat := List.range 300
def impatient (k : Kitchen) (seconds : Nat) : Workshop := {k.shop with dishes := k.shop.dishes.map fun d => {d with patience := seconds*20}}

/-- The strongest fixed roles for three cooks that `Engine.bestSplit` finds at each stop, with and without one role that all cooks share. The search takes minutes, so
it runs outside of this file. Run it again after a change of a kitchen. -/
def posts : List (List (List (List String))) := [
  [[["cut kelp"],["boil kelp broth"],["serve"]]],
  [[["cut kelp","cut root"],["boil kelp broth","boil root stew","serve"],["wash"]],
   [["cut kelp","boil kelp broth"],["cut root","boil kelp broth"],["boil root stew","wash","serve","boil kelp broth"]]],
  [[["cut kelp","cut root"],["boil kelp broth","wash","serve"],["boil root stew"]]],
  [[["cut kelp"],["boil kelp broth","fry crab","serve"],["fill bun","wash"]],
   [["cut kelp","serve"],["boil kelp broth","fry crab","serve"],["fill bun","wash","serve"]]],
  [[["cut kelp","cut root"],["boil root stew","wash","serve"],["fry crab","fill bun"]],
   [["cut kelp","cut root","boil root stew"],["boil root stew","fill bun","wash","serve"],["fry crab","boil root stew"]]]]
/-- The score of good cooks with fixed roles as a share of the score of the free plan. -/
def fixedShare (k : Nat → Kitchen) (roles : List (List String)) : Rat :=
  let n := roles.length
  meanScore (rounds k {good with roles} n runs first)/meanScore (rounds k good n runs first)
/-- One cook cuts in the west and one cook does the rest in the east. -/
def banks : List (List String) := [["cut kelp","cut root"],["boil kelp broth","boil root stew","wash","serve"]]

/-! ## Flow of play. The strain is an estimate of the designer. -/

/-- A round takes three minutes, so the longest times without a reward and without a rest are as long as a round. -/
def flow : Flow := {quiet := 180, push := 180, beats := [
  {name := "Shallows", seconds := 150, role := .teach, skill := "keep the pots busy", strain := 2, reward := "stars and a red lantern",
    story := "The first boats of the festival are hungry.", art := ["knife on wood","bubbles in a pot","paper lanterns"]},
  {name := "Drift one", seconds := 20, role := .rest, strain := 1, story := "The raft passes a dark mill.", art := ["mill wheel","crickets"]},
  {name := "Reed Bend", seconds := 180, role := .test, skill := "keep the pots busy", strain := 4, reward := "stars and a green lantern", art := ["splash in a sink","reeds"]},
  {name := "Drift two", seconds := 20, role := .rest, strain := 1, story := "Two rafts are tied together.", art := ["rope creak"]},
  {name := "Twin Rafts", seconds := 180, role := .teach, skill := "pass food on", strain := 5, reward := "stars and a blue lantern", art := ["smoke over a pot","alarm bell","shelf"]},
  {name := "Drift three", seconds := 20, role := .rest, strain := 1, story := "Smoke stands over the river.", art := ["low sun","drum far away"]},
  {name := "Smoke Barge", seconds := 180, role := .test, skill := "keep the pots busy", strain := 6, reward := "stars and a white lantern", art := ["hiss of a pan","crab shell"]},
  {name := "Drift four", seconds := 20, role := .rest, strain := 1, story := "The locks open for the last night.", art := ["chains","water behind a gate"]},
  {name := "Lock Gates", seconds := 180, role := .twist, skill := "pass food on", strain := 7, reward := "the great lantern", story := "All boats light their lanterns.",
    art := ["sliding gate","belt","fireworks"]}]}
/-- The rounds have a fixed time. Lost orders and ruined parts of two weak cooks are the trouble. -/
def measures : List Flow.Measure := stops.map fun k =>
  let time := ((k 2).shop.time/20).toFloat
  {beat := (k 2).name,best := some time,usual := some time
   trouble := some ((meanOf (rounds k weak 2 runs first) fun x => (x.missed.sum + x.ruined.sum : Nat)).floor.toNat.toFloat)}

def brief : List (Brief Nat) := [
  ⟨1,"Kitchens",[``rafts,``places,``all],[
    .sample "The solids, stations and recipes are valid" (rafts.all (·.issues == []) && places.all (·.issues == []) && all.all (·.shop.issues == []))]⟩,
  ⟨2,"Recipes",[``fill,``wash,``order],[
    .sample "One weak cook makes each dish in time from an empty kitchen" (all.all fun k => k.shop.late {weak with workers := 1} == ([],[])),
    .review "Cook each dish once in the engine. Then correct the times of the steps."]⟩,
  ⟨3,"Orders",[``tide],[
    .sample "At most two other orders come before a dish returns" (stops.all fun k => (k 2).shop.longestDrought deals seeds ≤ 2),
    .sample "Twelve orders have the same price for each seed" (stops.all fun k => let (a,b) := (k 2).shop.spread 12 seeds; a == b),
    .sample "Independent draws would hide a dish for more than eight orders" (8 < (independent bend).longestDrought deals seeds)]⟩,
  ⟨4,"Possible scores",[``good],[
    .sample "One and four good cooks stay below the upper limit and get a quarter of it" (between (1/4) stops)]⟩,
  ⟨5,"Stars",[``stars,``goals,``weak,``usual],[
    .sample "Each team gets its own star in half of the rounds and the third star stays special" (missed stars == []),
    .sample "Starts one meter to the west change no mean score of two usual cooks by a tenth" (stops.all fun k => let q := ratio (west k) k usual 2; 9/10 < q && q < 11/10),
    .review "Record the scores of real teams. Then set the stars again."]⟩,
  ⟨6,"Use of each cook",[``usual,``good],[
    .sample "Each cook of a usual and of a good team is of use" (stops.all fun k => spare k usual == [] && spare k good == []),
    .sample "Boards at the edge would make the third and the fourth cook useless" (spare shallowsDraft usual == [3,4])]⟩,
  ⟨7,"Bottleneck",[``usual],[
    .sample "One more bench of a kind raises the score of four usual cooks by less than a sixth" (stops.all fun k => (gains k).all (·.2 < 1/6)),
    .sample "A pot helps the most at Reed Bend" (((gains bend true).head?).any (·.1.startsWith "pot"))]⟩,
  ⟨8,"Narrow places",[``bend,``bendWith],[
    .sample "No usual cook stands behind a partner for a tenth of the round" (stops.all fun k => queue k < 1/10),
    .sample "An aisle of one meter would double the time behind a partner" (2*queue bend < queue (bendWith 1)),
    .review "Watch where players push each other. Compare the places with the list of the simulation."]⟩,
  ⟨9,"Roles",[``posts,``banks],[
    .sample "Three cooks with the strongest fixed roles of the search lose a tenth of the score" ((stops.zip posts).all fun (k,l) => l.all fun s => fixedShare k s < 9/10),
    .sample "At Twin Rafts two cooks with fixed roles lose less than a tenth" (9/10 < fixedShare twin banks),
    .review "Listen to teams of two to four players. Count the calls that change a plan."]⟩,
  ⟨10,"Burned food",[``fry,``boil],[
    .sample "Nothing burns at the first two stops" ([shallows,bend].all fun k => ruined k weak 2 == 0),
    .sample "One and four weak cooks ruin a part in every second round at each later stop" ((stops.drop 2).all fun k => [1,4].all fun n => 1/2 < ruined k weak n),
    .sample "Two and four usual cooks ruin at most two parts in a round" (stops.all fun k => [2,4].all fun n => ruined k usual n ≤ 2)]⟩,
  ⟨11,"Changing raft",[``gateFor,``locks],[
    .sample "The gate costs two to four usual cooks a tenth of the score" ([2,3,4].all fun n => ratio locks (still locks) usual n < 9/10),
    .sample "The belt gives two to four good cooks more score" ([2,3,4].all fun n => 21/20 < ratio locks (locksWith false) good n),
    .sample "A closed row of shelves would leave one cook without a dish" ((rounds (twinWith [0,1,2,3,4,5]) good 1 runs first).all fun x => x.served.sum == 0)]⟩,
  ⟨12,"Order of the stops",[``stops],[
    .sample "Each stop teaches one or two new things" (crowdedLessons (stops.map fun k => ((k 2).name,(k 2).shop)) == [])]⟩,
  ⟨13,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No person has played these kitchens yet, so no aim is confirmed. -/

def version : String := Brief.version (all.map fun k => (k.place,k.shop.steps,k.shop.dishes,k.shop.stream,k.shop.time),stars)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Finds each station in the first seconds.",[],[]⟩,
  ⟨2,"Trusts that each order can be made.",[
    .limit "One weak cook makes each dish in time from an empty kitchen" (.derived [``order] "An impossible order feels unfair.")],[]⟩,
  ⟨3,"Plans for the next order and does not hope for luck.",[
    .limit "At most two other orders come before a dish returns" (.derived [``tide] "A bag holds each dish once."),
    .limit "Twelve orders have the same price for each seed" (.derived [``tide] "Twelve orders are whole bags."),
    .limit "Independent draws would hide a dish for more than eight orders" fit],[]⟩,
  ⟨4,"Believes that the team can still do better.",[.limit "One and four good cooks stay below the upper limit and get a quarter of it" fit],
    ["The upper limit is up to four times the score of the good team, so the best possible score stays unknown."]⟩,
  ⟨5,"Wants to repeat a stop for the next star.",[
    .limit "Each team gets its own star in half of the rounds and the third star stays special" fit,
    .limit "Starts one meter to the west change no mean score of two usual cooks by a tenth" (.assumed "A star must not depend on one step.")],[]⟩,
  ⟨6,"Feels needed in a team of each size.",[
    .limit "Each cook of a usual and of a good team is of use" (.assumed "Players notice a tenth of the score of one cook."),
    .limit "Boards at the edge would make the third and the fourth cook useless" fit],
    ["The fourth cook of a weak team adds little at each stop in the simulation."]⟩,
  ⟨7,"Discovers which station must never rest.",[
    .limit "One more bench of a kind raises the score of four usual cooks by less than a sixth" fit,.limit "A pot helps the most at Reed Bend" fit],[]⟩,
  ⟨8,"Laughs about a blocked way and finds another one.",[
    .limit "No usual cook stands behind a partner for a tenth of the round" (.assumed "More waiting is no fun."),
    .limit "An aisle of one meter would double the time behind a partner" fit],[]⟩,
  ⟨9,"Talks with the team and changes the plan during a round.",[
    .limit "Three cooks with the strongest fixed roles of the search lose a tenth of the score" (.derived [``posts] "Talk needs a reason."),
    .limit "At Twin Rafts two cooks with fixed roles lose less than a tenth" fit],
    ["Two cooks at Twin Rafts need no talk after they choose a side."]⟩,
  ⟨10,"Hears the alarm and runs.",[
    .limit "Nothing burns at the first two stops" (.derived [``boil] "Burning is a lesson of the third stop."),
    .limit "One and four weak cooks ruin a part in every second round at each later stop" fit,.limit "Two and four usual cooks ruin at most two parts in a round" fit],[]⟩,
  ⟨11,"Learns the rhythm of the gate and prepares for it.",[
    .limit "The gate costs two to four usual cooks a tenth of the score" fit,.limit "The belt gives two to four good cooks more score" fit,
    .limit "A closed row of shelves would leave one cook without a dish" fit],["The gate costs a single cook almost nothing in the simulation."]⟩,
  ⟨12,"Meets few new things at a time.",[
    .limit "Each stop teaches one or two new things" (.assumed "Two new things fit into one round.")],[]⟩,
  ⟨13,"Rests between two loud rounds.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 13) rows
  -- The samples with many rounds use a broken version, because a change of each number would play all rounds again.
  guardBriefSamples rows ``brief (tries := 200) (tools := [``runs,``first,``starRuns,``deals,``seeds,``measures]) (broken := [
    ("One weak cook makes each dish in time from an empty kitchen",(impatient (smoke 1) 15).late {weak with workers := 1} == ([],[])),
    ("At most two other orders come before a dish returns",(independent bend).longestDrought deals seeds ≤ 2),
    ("Twelve orders have the same price for each seed",let (a,b) := (independent bend).spread 12 seeds; a == b),
    ("Independent draws would hide a dish for more than eight orders",8 < (bend 2).shop.longestDrought deals seeds),
    ("One and four good cooks stay below the upper limit and get a quarter of it",between 1 [shallows]),
    ("Each team gets its own star in half of the rounds and the third star stays special",missed [[[75,125,130],[75,125,130],[75,125,130],[75,125,130]]] == []),
    ("Starts one meter to the west change no mean score of two usual cooks by a tenth",9/10 < ratio (west (twinWith [0,1,2,3,4,5]) 5) (twinWith [0,1,2,3,4,5]) usual 2),
    ("Each cook of a usual and of a good team is of use",spare shallowsDraft usual == [] && spare shallowsDraft good == []),
    ("Boards at the edge would make the third and the fourth cook useless",spare shallows usual == [3,4]),
    ("One more bench of a kind raises the score of four usual cooks by less than a sixth",(gains fun n => let k := shallows n
      {k with shop := {k.shop with stations := k.shop.stations.filter (·.name != "pot B")}}).all (·.2 < 1/6)),
    ("A pot helps the most at Reed Bend",((gains locks true).head?).any (·.1.startsWith "pot")),
    ("No usual cook stands behind a partner for a tenth of the round",queue shallowsDraft < 1/10),
    ("An aisle of one meter would double the time behind a partner",2*queue bend < queue bend),
    ("Three cooks with the strongest fixed roles of the search lose a tenth of the score",fixedShare twin banks < 9/10),
    ("At Twin Rafts two cooks with fixed roles lose less than a tenth",9/10 < fixedShare shallows [["cut kelp"],["boil kelp broth","serve"]]),
    ("Nothing burns at the first two stops",ruined twin weak 2 == 0),
    ("One and four weak cooks ruin a part in every second round at each later stop",1/2 < ruined bend weak 2),
    ("Two and four usual cooks ruin at most two parts in a round",ruined smoke weak 4 ≤ 2),
    ("The gate costs two to four usual cooks a tenth of the score",ratio (still locks) (still locks) usual 2 < 9/10),
    ("The belt gives two to four good cooks more score",21/20 < ratio (locksWith false) (locksWith false) good 2),
    ("A closed row of shelves would leave one cook without a dish",(rounds twin good 1 runs first).all fun x => x.served.sum == 0),
    ("Each stop teaches one or two new things",crowdedLessons ([shallows,bend,locks].map fun k => ((k 2).name,(k 2).shop)) == []),
    ("The simulation contradicts no time and no strain",(({flow with beats := flow.beats.map fun b => {b with seconds := b.seconds/2}} : Flow).clashes measures).isEmpty)])
  guardBriefMap rows (Brief.MapTopic.workshops ++ Brief.MapTopic.direction) [("Solids",[1]),("Stations",[1]),("Recipes",[2]),("Orders",[3]),("Teams",[5]),
    ("Possible scores",[4]),("Stars",[5]),("Bottleneck",[7]),("Use of each worker",[6]),("Narrow places",[8]),("Fixed roles",[9]),("Changing floor",[11]),
    ("Lessons in order",[12]),("Flow of play",[13])]
  guardBriefFlow aims 13 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 13)
end GamelibTest.LanternRaft
