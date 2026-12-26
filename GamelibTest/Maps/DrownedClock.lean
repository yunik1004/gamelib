import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Space.Blockout.Crew.Bound
import Gamelib.Space.Blockout.Crew.Compare
import Gamelib.Space.Blockout.Crew.Timing

/-!
# Drowned Clock | Five rooms for two divers with different powers

Two siblings dive into a clock tower under the sea and want to start its bell again. Nell whistles, and a machine stops while she whistles. Oren hums, and an old
coral grows out of the wall while he hums. Neither of them can walk during this. So one of them always makes the way of the other one.

The first room teaches the coral and the second one the whistle. The third room needs both powers in turn. In the fourth room the old machines remember a power for
three seconds, so both run together. In the last room the tower floods from below.

Lengths are meters. The first axis points along the way through the room, the second to the left and the third up.
-/
namespace GamelibTest.DrownedClock
open Gamelib Blockout Blockout.Crew Gamelib.DesignDoc

/-- Both divers have the same body. A jump crosses less than four meters. -/
def diver : Runner := {speed := 5}

/-! ## Parts of a room -/

/-- A box from its ends along the three axes. -/
def slab (name : String) (x0 x1 y0 y1 z0 z1 : Float) : Solid := .box name ⟨(x0+x1)/2,(y0+y1)/2,(z0+z1)/2⟩ ⟨x1-x0,y1-y0,z1-z0⟩
/-- A press falls to the floor and rises 2.6 meters again in `loop` seconds. It is so high that nobody passes above it, also not from the head of a friend. Each touch hurts. Each press is five meters long, so nobody runs through in one loop. -/
def press (name : String) (x0 x1 y0 y1 : Float) (z : Float := 0) (needs : List String := []) (loop : Float := 2) : Solid :=
  {slab name x0 x1 y0 y1 z (z+6) with drive := .path #[{},⟨0,0,2.6⟩] loop, hurts := true, needs}
def coral (name : String) (x0 x1 y0 y1 : Float) (z : Float := 0) : Solid := slab name x0 x1 y0 y1 (z-0.4) z
def valve (x y : Float) : Solid := {Solid.box "valve" ⟨x,y,0.6⟩ ⟨0.6,2.4,1.2⟩ with kind := .item}
/-- The outer walls go down below the water, so a fall ends inside the room. -/
def sides (long : Float) : List Solid := [slab "north wall" (-2) long 4 5 (-6) 8,slab "south wall" (-2) long (-5) (-4) (-6) 8,
  slab "west wall" (-2) (-1) (-5) 5 (-6) 8,slab "east wall" long (long+1) (-5) 5 (-6) 8]
def stops (solid : String) (lasts : Float := 0) (reach : Float := 4) : Power := {solid, effect := .pin, reach, lasts}
def grows (solid : String) (lasts : Float := 0) : Power := {solid, effect := .show_, lasts}
def room (solids : List Solid) (finish : Float) (nell oren : List Power) (high : Float := 0) : Crew := {
  level := {solids := solids.toArray, floor := -4}
  mates := [{name := "Nell", start := ⟨0,2,0⟩, body := diver, powers := nell},{name := "Oren", start := ⟨0,-2,0⟩, body := diver, powers := oren}]
  finish := ⟨⟨finish,0,high+0.8⟩,⟨5,7,2⟩⟩, hidden := (oren.map (·.solid)).eraseDups, firm := true}

/-- A press has a loop of 80 steps. The search starts a whistle in each quarter of it. -/
def quarters : List Nat := [0,20,40,60]
def quest (spots : List Spot) (groups : List (List String) := []) : Quest :=
  {states := 300, angles := [0,180,90,270], waits := quarters, groups, spots := .near "start" ⟨0,0,0⟩ 2.6 :: spots}

/-! ## Room 1. The coral carries Nell to a valve that opens the gate of Oren. -/

def reef (gap : Float := 8) : Crew := let e := 5+gap
  room (sides (e+9) ++ [slab "hall" (-1) 5 (-4) 4 (-1) 0,slab "south lane" 5 e (-4) 0 (-1) 0,slab "far side" e (e+9) (-4) 4 (-1) 0,
    slab "divider" 5 (e+2) 0 0.5 (-1) 8,{slab "gate" 9 9.4 (-4) 0 0 8 with needs := ["valve"]},coral "coral" 5 e 0.5 4,valve (e+1) 2.2]) (e+6) [] [grows "coral"]
def reefQuest : Quest := quest [.near "edge" ⟨3.8,0,0⟩ 1,.near "valve" ⟨14,2.2,0⟩ 0.8 (item := "valve")]

/-! ## Room 2. Nell stops the press while Oren runs through. Behind it he shuts it off. -/

def crusher (long : Float := 5) : Crew := room (sides 22 ++ [slab "hall" (-1) 22 (-4) 4 (-1) 0,press "press" 6 (6+long) (-4) 4 0 ["valve"],valve 13 0]) 19
  [stops "press"] []
def crusherQuest : Quest := quest [.near "edge" ⟨3.8,0,0⟩ 1,.near "valve" ⟨13,0,0⟩ 0.8 (item := "valve")]

/-! ## Room 3. Both powers in turn, like two frogs that jump over each other. -/

def frogs : Crew := room (sides 29 ++ [slab "south lane" (-1) 29 (-4) 0 (-1) 0,slab "north lane" (-1) 9 0 4 (-1) 0,slab "north end" 16 29 0 4 (-1) 0,
  slab "divider" (-1) 21 0 0.5 (-1) 8,press "press A" 5 10 (-4) 0,press "press B" 15 20 (-4) 0,coral "coral" 9 16 0.5 4]) 26
  [stops "press A",stops "press B"] [grows "coral"]
def frogsQuest : Quest := quest [.near "Nell at A" ⟨5,2,0⟩ 1,.near "between" ⟨12.5,-2,0⟩ 1,.near "Nell at B" ⟨18,2,0⟩ 1]

/-! ## Room 4. The twist. The old machines remember a power for `lasts` seconds. -/

def dash (lasts : Float := 3) (gap : Float := 6) : Crew := let e := 5+gap
  room (sides (e+15) ++ [slab "hall" (-1) 5 (-4) 4 (-1) 0,slab "far side" e (e+15) (-4) 4 (-1) 0,coral "old coral" 5 e (-4) 4,
    press "old press" (e+0.4) (e+5.4) (-4) 4]) (e+12) [stops "old press" lasts 8] [grows "old coral" lasts]
def dashQuest : Quest := quest [.near "Nell at the edge" ⟨4.3,1.5,0⟩ 0.7,.near "Oren at the edge" ⟨4.3,-1.5,0⟩ 0.7] [["Nell","Oren"]]

/-! ## Room 5. The chase. The water rises by `rise` meters each second after `calm` seconds. -/

def tide (rise : Float := 0.25) (calm : Float := 4) : Crew :=
  let c := room (sides 38 ++ [slab "south 0" (-1) 11 (-4) 0 (-1) 0,slab "south 1" 11 24 (-4) 0 (-1) 1,slab "south 2" 24 38 (-4) 0 (-1) 2,
    slab "north 0" (-1) 8 0 4 (-1) 0,slab "north 1" 14 23 0 4 (-1) 1,slab "north 2" 29 38 0 4 (-1) 2,slab "divider" (-1) 30 0 0.5 (-1) 9,
    press "press A" 4 9 (-4) 0,press "press B" 16 21 (-4) 0 1,coral "coral A" 8 14 0.5 4 1,coral "coral B" 23 29 0.5 4 2]) 35
    [stops "press A",stops "press B"] [grows "coral A",grows "coral B"] 2
  {c with level := {c.level with floor := -3, rise, calm}}
def tideQuest : Quest := quest [.near "Nell at A" ⟨5,2,0⟩ 1,.near "after A" ⟨10,-2,0⟩ 0.8,.near "Nell at B" ⟨17,2,1⟩ 1.5,.near "after B" ⟨22.5,-2,1⟩ 1]

/-! ## Solutions of the designer. The search finds the moment of each whistle, and the physics decides whether the plan works. -/

structure Dive where
  name : String
  crew : Crew
  quest : Quest
  plan : List Order
def dashPlan : List Order := [.go ["Nell"] "Nell at the edge",.go ["Oren"] "Oren at the edge",.use "Nell",.use "Oren",.go ["Nell","Oren"] "finish"]
def dives : List Dive := [
  ⟨"reef",reef,reefQuest,[.go ["Oren"] "edge",.use "Oren",.go ["Nell"] "valve",.go ["Oren"] "finish",.go ["Nell"] "finish"]⟩,
  ⟨"crusher",crusher,crusherQuest,[.go ["Nell"] "edge",.use "Nell",.go ["Oren"] "valve",.go ["Oren"] "finish",.go ["Nell"] "finish"]⟩,
  ⟨"frogs",frogs,frogsQuest,[.go ["Nell"] "Nell at A",.use "Nell",.go ["Oren"] "between",.use "Oren",.go ["Nell"] "Nell at B",.use "Nell",
    .go ["Oren"] "finish",.go ["Nell"] "finish"]⟩,
  ⟨"dash",dash,dashQuest,dashPlan⟩,
  ⟨"tide",tide,tideQuest,[.go ["Nell"] "Nell at A",.use "Nell",.go ["Oren"] "after A",.use "Oren",.go ["Nell"] "Nell at B",.use "Nell",
    .go ["Oren"] "after B",.use "Oren",.go ["Nell"] "finish",.go ["Oren"] "finish"]⟩]
def Dive.stage (d : Dive) : Stage := d.crew.stage d.quest.seconds
def Dive.fit (d : Dive) : Option Node := d.stage.fit d.quest d.plan
def Dive.legs (d : Dive) (spare : Float := 0.2) : Option (List Leg) := d.fit.map fun n => d.stage.tighten n.legs.reverse spare
def solutions : List (Dive × Option (List Leg)) := dives.map fun d => (d,d.legs)
def takes : List (Option Take) := solutions.map fun (d,l) => l.map d.stage.replay

/-- The moments at which each whistle works, out of ten in one loop of the press. -/
def Dive.moments (d : Dive) : List Nat :=
  (d.fit.map fun n => (d.stage.windows {d.quest with waits := (List.range 10).map (· * 8)} n.orders).map (·.2.length)).getD []
def solves (d : Dive) : Bool := d.fit.isSome
/-- The last room with another water. -/
def flood (rise calm : Float) : Dive := ⟨"tide",tide rise calm,tideQuest,(dives.getLast?.map (·.plan)).getD []⟩

/-! ## Who and what is needed. The bound covers every play without a hit. -/

/-- The bound allows a way for a crew. -/
def open_ (c : Crew) : Bool := c.bound != .impossible
/-- The divers whom a room can spare. -/
def free (c : Crew) : List String := (c.mates.map (·.name)).filter fun n => open_ (c.without n)
/-- The powers that a room can spare. -/
def idlePowers (c : Crew) : List (String × String) :=
  (c.mates.flatMap fun m => m.powers.map fun (p : Power) => (m.name,p.solid)).filter fun (n,k) => open_ (c.unable n k)
/-- The same room with presses of another height. -/
def pressed (high : Float) (c : Crew) : Crew := {c with level := {c.level with solids := c.level.solids.map fun s => match s.shape with
  | .box v => if s.hurts then {s with shape := .box {v with z := high}, at_ := {s.at_ with z := s.at_.z + (high-v.z)/2}} else s
  | _ => s}}
/-- The first sizes: a gap of seven meters in the reef, a gap of five meters in the dash and presses three meters high. For each of them the bound leaves a way without a diver or
without a power. No play of such a way is known. The divers need a proof, so the rooms got larger sizes. -/
def firstSizes (reefGap : Float := 7) (dashGap : Float := 5) (high : Float := 3) : Bool :=
  idlePowers (reef reefGap) != [] && free (dash 3 dashGap) != [] && [crusher,frogs,tide].all fun c => idlePowers (pressed high c) != []
/-- One diver alone finds a way through the second room with a short press. -/
def runsAlone (long : Float) : Bool := !((crusher long).spare {crusherQuest with states := 100, waits := [0,40], depth := 8}).isEmpty

/-! ## The exact map of the third room -/

inductive Place where | north | lane | between | east deriving Repr, BEq, DecidableEq, Hashable
abbrev Map := AreaMap.Crew Place Unit
def both (a b : Place) (who : Nat) (helper : Nat) (from_ : Place) : List (AreaMap.Crew.Way Place Unit) :=
  [{src := a, dst := b, who := [who], helps := [{place := from_, who := [helper]}]},{src := b, dst := a, who := [who], helps := [{place := from_, who := [helper]}]}]
/-- Nell has the number zero and Oren the number one. -/
def frogMap : Map := {
  places := [.north,.lane,.between,.east]
  ways := both .lane .between 1 0 .north ++ both .north .east 0 1 .between ++ both .north .east 0 1 .east ++ both .between .east 1 0 .east}
def frogRooms : Crew.Reading Place Unit := {rooms := [(.north,⟨⟨4,2.25,2⟩,⟨10,3.5,6⟩⟩),(.lane,⟨⟨2,-2,2⟩,⟨6,4,6⟩⟩),
  (.between,⟨⟨10,-2,2⟩,⟨10,4,6⟩⟩),(.east,⟨⟨22.5,0,2⟩,⟨13,8,6⟩⟩)]}
def begin_ : List (Nat × Place) := [(0,.north),(1,.lane)]
def home (p : AreaMap.Crew.Party Place Unit) : Bool := p.at_.all (·.2 == .east)
def exact (m : Map) : Bool := m.issues begin_ == [] && (m.softlock begin_ home 20 matches .safe _) &&
  begin_.all fun one => m.walkthrough [one] home 20 matches .unreachable
/-- No walk that the search finds leaves the map, and from each found state both divers can still finish. -/
def agrees (m : Map) (states : Nat := 150) (cell : Float := 1) : Bool :=
  let s := frogs.stage
  let a := s.explore {frogsQuest with states, cell}
  let g := s.compare a frogRooms m begin_
  !a.wins.isEmpty && a.dead.isEmpty && !a.cut && g.none
/-! ## Flow of play. The times and the strain are estimates of the designer. -/

/-- The replay knows the answer. New players talk and try first, so the times may be much longer. -/
def flow : Flow := {slack := 15, quiet := 90, push := 150, beats := [
  {name := "Two voices", seconds := 30, role := .story, strain := 1, reward := "a whistle and a song", story := "The bell of the drowned town is silent.",
    art := ["whistle","hum","green light"]},
  {name := "Reef", seconds := 60, role := .teach, skill := "make a way for the other one", strain := 2, reward := "an open gate", art := ["coral grows","valve"]},
  {name := "Crusher", seconds := 60, role := .teach, skill := "stop a machine in time", strain := 4, reward := "a silent press", art := ["press thud","whistle echo"]},
  {name := "Bell keeper", seconds := 25, role := .rest, strain := 2, reward := "a drawing of the bell", story := "The keeper stopped the bell to save the town.", art := ["wall drawing"]},
  {name := "Frogs", seconds := 90, role := .test, skill := "make a way for the other one", strain := 5, reward := "the key room", art := ["two lanes","press thud"]},
  {name := "Air pocket", seconds := 20, role := .rest, strain := 2, reward := "a calm view of the clock", art := ["bubbles","large gears"]},
  {name := "Old machines", seconds := 75, role := .twist, skill := "stop a machine in time", strain := 7, reward := "the bell rope", art := ["rusty press","fading tone"]},
  {name := "Flood", seconds := 100, role := .test, skill := "stop a machine in time", strain := 9, reward := "the bell rings",
    story := "The bell wakes the town, and the water falls.", art := ["rising water","bell"]}]}
/-- The times of the replays, written down once, because the replays take long. A sample compares them with `takes`. -/
def best : List Float := [6.4,6.7,9.075,6.225,16]
def asStored : Bool := (takes.zip best).all fun (t,b) => t.any fun t => (t.seconds-b).abs < 0.01
def measures : List Flow.Measure := (best.zip ["Reef","Crusher","Frogs","Old machines","Flood"]).map fun (t,beat) => {beat, best := some t}

def brief : List (Brief Nat) := [
  ⟨1,"Rooms",[``reef,``crusher,``frogs,``dash,``tide],[
    .sample "The solids, the players and the searches are valid" (dives.all fun d => d.crew.issues == [] && d.quest.issues d.crew == [])]⟩,
  ⟨2,"Divers",[``diver,``stops,``grows],[
    .sample "A jump crosses less than the smallest gap" (2*diver.jump/18*diver.speed < 6),
    .review "Measure the speed and the jump in the engine. Then correct the numbers."]⟩,
  ⟨3,"Solutions",[``dives],[
    .sample "The plan of each room brings both divers to the exit" (takes.all (·.any (·.won))),
    .review "Watch two new players. Write down each solution that is not in the plan."]⟩,
  ⟨4,"Both divers",[``dives],[
    .sample "The bound leaves no way for one diver" (dives.all (free ·.crew == [])),
    .sample "One diver runs through a press of two meters" (runsAlone 2)]⟩,
  ⟨5,"Both powers",[``stops,``grows],[
    .sample "The bound leaves no way without any of the powers" (dives.all (idlePowers ·.crew == [])),
    .sample "The bound proves nothing for the first sizes of the gaps and the presses" firstSizes]⟩,
  ⟨6,"Exact map",[``frogMap],[
    .sample "On the map both divers always can finish, and one never does" (exact frogMap)]⟩,
  ⟨7,"Dead ends",[``frogs,``frogRooms],[
    .sample "The found walks of the third room fit the map and leave a way to the exit" (agrees frogMap)]⟩,
  ⟨8,"Timing",[``quarters,``press],[
    .sample "Each whistle of rooms two and three works at three of ten moments" (((dives.drop 1).take 2).all fun d => d.moments.all (3 ≤ ·)),
    .review "Test the whistle with real players and with a delay of the network."]⟩,
  ⟨9,"Waiting",[``dives],[
    .sample "Each diver acts for three seconds and waits at most three seconds in one piece"
      (asStored && takes.all (·.any fun t => t.shares.all fun s => 3 ≤ s.acts && s.longest ≤ 3)),
    .review "A diver who stops the coral early drops the other one. Ask whether that is funny or annoying."]⟩,
  ⟨10,"Memory of the old machines",[``dash],[
    .sample "The plan works with a memory of three seconds and not with one second" (solves {name := "dash", crew := dash, quest := dashQuest, plan := dashPlan} &&
      !solves {name := "dash", crew := dash 1, quest := dashQuest, plan := dashPlan})]⟩,
  ⟨11,"Flood",[``tide],[
    .sample "The plan still works if the water rises four seconds earlier" (solves (flood 0.25 0)),
    .sample "The plan fails if the water rises twice as fast" (!solves (flood 0.5 4))]⟩,
  ⟨12,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No pair has played these rooms yet, so no aim is confirmed. -/

def version : String := Brief.version (reef,crusher,frogs,dash,tide)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the way of the other one before the own way.",[],[]⟩,
  ⟨2,"Knows at once that no jump helps here.",[
    .limit "A jump crosses less than the smallest gap" (.derived [``diver] "The first idea is to jump alone.")],[]⟩,
  ⟨3,"Cheers when both stand at the exit.",[.limit "The plan of each room brings both divers to the exit" (.derived [``dives] "Each room needs an end.")],[]⟩,
  ⟨4,"Never plays for two.",[
    .limit "The bound leaves no way for one diver" (.derived [``dives] "A strong player must not carry a weak one."),
    .limit "One diver runs through a press of two meters" fit],[]⟩,
  ⟨5,"Is proud of the own power and envies the other one.",[
    .limit "The bound leaves no way without any of the powers" (.derived [``dives] "A power that nobody needs is no power."),
    .limit "The bound proves nothing for the first sizes of the gaps and the presses" fit],[]⟩,
  ⟨6,"Explains the third room with two hands.",[
    .limit "On the map both divers always can finish, and one never does" (.derived [``frogMap] "Nobody must restart because of a friend.")],[]⟩,
  ⟨7,"Tries things without fear of a dead end.",[
    .limit "The found walks of the third room fit the map and leave a way to the exit" (.derived [``frogMap] "A wrong step must stay repairable.")],[]⟩,
  ⟨8,"Hears the right moment.",[.limit "Each whistle of rooms two and three works at three of ten moments" fit],[]⟩,
  ⟨9,"Has something to do while the other one runs.",[
    .limit "Each diver acts for three seconds and waits at most three seconds in one piece" fit],[]⟩,
  ⟨10,"Shouts three, two, one and runs.",[
    .limit "The plan works with a memory of three seconds and not with one second" (.derived [``dash] "The tone must fade behind the runners, not in front of them.")],[]⟩,
  ⟨11,"Looks down only once.",[
    .limit "The plan still works if the water rises four seconds earlier" (.derived [``tide] "A pair needs time for one mistake."),
    .limit "The plan fails if the water rises twice as fast" fit],[]⟩,
  ⟨12,"Wants to swap the roles and play again.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 12) rows
  -- A search takes seconds, so these samples get a broken version of the design and no random changes.
  guardBriefSamples rows ``brief (tries := 200) (tools := [``begin_,``home,``measures]) (broken := [
    ("The plan of each room brings both divers to the exit",solves {name := "dash", crew := dash 1, quest := dashQuest, plan := dashPlan}),
    ("The bound leaves no way for one diver",free (crusher 2) == []),
    ("One diver runs through a press of two meters",runsAlone 5),
    ("The bound leaves no way without any of the powers",idlePowers (crusher 2) == []),
    ("The bound proves nothing for the first sizes of the gaps and the presses",firstSizes 8 6 6),
    ("The found walks of the third room fit the map and leave a way to the exit",agrees {frogMap with ways := frogMap.ways.drop 2} 60 2),
    ("Each whistle of rooms two and three works at three of ten moments",(dives.drop 1).take 1 |>.all fun d => d.moments.all (5 ≤ ·)),
    ("Each diver acts for three seconds and waits at most three seconds in one piece",takes.all (·.any fun t => t.shares.all (·.longest ≤ 1))),
    ("The plan works with a memory of three seconds and not with one second",solves {name := "dash", crew := dash 2, quest := dashQuest, plan := dashPlan}),
    ("The plan still works if the water rises four seconds earlier",solves (flood 0.5 0)),
    ("The plan fails if the water rises twice as fast",!solves (flood 0.25 4))])
  guardBriefMap rows (Brief.MapTopic.together ++ Brief.MapTopic.powers ++ Brief.MapTopic.direction) [("Level and players",[1]),("Player body",[2]),
    ("Complete solution",[3]),("Fewer players",[4]),("Exact map",[6]),("Dead ends",[7]),("Waiting",[9]),("Timing",[8,10,11]),("Powers",[2]),
    ("Needed powers",[5]),("Flow of play",[12])]
  guardBriefFlow aims 12 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 12)
end GamelibTest.DrownedClock
