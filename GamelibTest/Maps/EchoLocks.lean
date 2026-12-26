import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Echo Locks | Three rooms with two openings

The player walks through a drowned observatory with a tuning fork. The fork opens two echoes, one blue and one amber, on
pale panels in the walls and floors. A body that enters one echo leaves the other one with the same speed.
The first room teaches the walk, the second one the fall and the third one the way of a crate.

Lengths are meters. The first axis points along the way through the room, the second to the left and the third up.
-/
namespace GamelibTest.EchoLocks
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box portal)

/-- The player steers in the air, but a long flight keeps most of its speed. -/
def runner : Runner := {speed := 5, jump := 6, drag := some 1}

/-! ## Echoes. The player chooses two panels of a room. -/

structure Panel where
  name : String
  at_ : Vec
  out : Vec
  width : Float := 1.6
  height : Float := 2.2
def echoes (a b : Panel) : List Solid :=
  [portal "blue" "amber" a.at_ a.out a.width a.height,portal "amber" "blue" b.at_ b.out b.width b.height]
def pairs (l : List Panel) : List (Panel × Panel) :=
  l.zipIdx.flatMap fun (a,i) => l.zipIdx.filterMap fun (b,j) => if i < j then some (a,b) else none
/-- The search can also steer back in the air. -/
def steer : Hunt := {decisions := 40, angles := [0,-35,35,180]}
def solve? (t : Trail) (hunt : Hunt := steer) : Option Float := (t.run? hunt).script?.bind fun s => if t.confirms s then some (seconds t.level s) else none
/-- The player comes down to the foot of a panel first. -/
def toward (a : Panel) (t : Trail) : Trail :=
  {t with marks := [{a.at_ with z := if a.out.z == 0 then a.at_.z - a.height/2 else a.at_.z}], near := 0.8, high := some 1}
/-- The placements that a search solves. The player can walk to either echo first. -/
def solutions (room : List Solid → Trail) (panels : List Panel) : List (String × String) :=
  (pairs panels).filterMap fun (a,b) =>
    if (solve? (toward a (room (echoes a b)))).isSome || (solve? (toward b (room (echoes a b)))).isSome then some (a.name,b.name) else none

/-! ## Room 1. A gap of thirteen meters -/

def hall : List Solid := [
  box "west floor" ⟨0,0,-1⟩ ⟨8,6,2⟩,box "east floor" ⟨21,0,-1⟩ ⟨8,6,2⟩,
  box "west wall" ⟨-5,0,1⟩ ⟨2,12,20⟩,box "east wall" ⟨26,0,1⟩ ⟨2,12,20⟩]
def west : Panel := {name := "west", at_ := ⟨-3.95,0,1.1⟩, out := ⟨1,0,0⟩}
def east : Panel := {name := "east", at_ := ⟨24.95,0,1.1⟩, out := ⟨-1,0,0⟩}
def lamp : Panel := {name := "lamp", at_ := ⟨-3.95,0,5⟩, out := ⟨1,0,0⟩}
def gap (more : List Solid := []) : Trail :=
  {level := {solids := (hall ++ more).toArray, runner, floor := -4}, start := {}, finish := ⟨⟨21,0,1⟩,⟨5,6,2⟩⟩}
/-- Without echoes nobody crosses the gap. -/
def gapShut : Barrier := gap.bars {low := ⟨-7,0,-5⟩, high := ⟨28,0,8⟩, drop := 1}

/-- The same panels lead up to a ledge below the lamp. -/
def ledge : Trail :=
  {gap (box "ledge" ⟨-2.9,0,3⟩ ⟨2.2,6,0.4⟩ :: echoes east lamp) with start := ⟨21,0,0⟩, finish := ⟨⟨-2.9,0,4⟩,⟨2.2,6,2⟩⟩}

/-! ## Room 2. A tower, a yard and a far ledge -/

def well (tower : Float := 8) : List Solid := [
  box "tower" ⟨0,0,tower/2⟩ ⟨4,6,tower⟩,box "yard" ⟨5,0,-0.5⟩ ⟨6,6,1⟩,box "divider" ⟨9,0,1⟩ ⟨2,12,20⟩,
  box "ledge" ⟨25,0,1⟩ ⟨8,6,4⟩,box "tower wall" ⟨-3,0,4⟩ ⟨2,12,28⟩,box "end wall" ⟨30,0,3⟩ ⟨2,12,24⟩]
def wellPanels (tower : Float := 8) : List Panel := [
  {name := "yard", at_ := ⟨4.5,0,0.05⟩, out := ⟨0,0,1⟩, width := 3, height := 3},
  {name := "high", at_ := ⟨10.05,0,7⟩, out := ⟨1,0,0⟩},{name := "low", at_ := ⟨10.05,0,2⟩, out := ⟨1,0,0⟩},
  {name := "tower", at_ := ⟨-1.95,0,tower+1.1⟩, out := ⟨1,0,0⟩}]
def fling (tower : Float := 8) (more : List Solid := []) : Trail :=
  {level := {solids := (well tower ++ more).toArray, runner, floor := -6}, start := ⟨-0.5,0,tower⟩, finish := ⟨⟨25,0,4⟩,⟨8,6,2.5⟩⟩}
def flight (tower : Float) : Option Float :=
  (wellPanels[0]?).bind fun a => (wellPanels[1]?).bind fun b => solve? (toward a (fling tower (echoes a b)))
def flingShut : Barrier := fling.bars {low := ⟨-5,0,-7⟩, high := ⟨32,0,16⟩, drop := 8}

/-! ## Room 3. A crate for the plate on the other side -/

def crate : Solid := {box "crate" ⟨-1,2,0.35⟩ ⟨0.7,0.7,0.7⟩ with drive := .free 20 1000, toss := some 2}
def plate : Solid := box "plate" ⟨19,2,0.05⟩ ⟨1.6,1.6,0.1⟩
/-- The door is wider than the floor. Otherwise the player jumps around it over the edge. -/
def door (wide : Float := 12) : Solid := {box "door" ⟨23,0,3⟩ ⟨0.5,wide,6⟩ with pressed := ["plate"]}
def side : Panel := {name := "side", at_ := ⟨17.5,-2.95,1.1⟩, out := ⟨0,1,0⟩}
def vault (exit : Panel := side) (wide : Float := 12) : Trail :=
  {level := {solids := (hall ++ [box "side wall" ⟨17.5,-4,2⟩ ⟨3,2,8⟩,plate,door wide,crate] ++ echoes west exit).toArray, runner, floor := -4}
   start := {}, marks := [⟨-1,1.4,0⟩,⟨-3.5,0,0⟩,⟨19,1.3,0⟩], near := 0.7, finish := ⟨⟨24.2,0,1⟩,⟨1.4,6,2⟩⟩}
def carrying : Hunt := {carry := true, width := 24, decisions := 50, angles := [0,-30,30,-90,90,180]}
def rooms : List Blockout := [gap (echoes west east),ledge,fling,vault].map (·.level)
/-- A longer search for a way without the crate. -/
def bare : Hunt := {carrying with width := 40, decisions := 160, carry := false}
/-- A draft with a panel behind the door. The player walks out next to the exit. -/
def leaky : Trail := {vault east with marks := [⟨-3.5,0,0⟩]}

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

/-- The simulation knows the answer. A new player thinks first, so the times may be much longer. -/
def flow : Flow := {slack := 15, beats := [
  {name := "Tuning fork", seconds := 20, role := .story, strain := 1, reward := "the fork",
    story := "The keeper left the observatory through a wall.", art := ["fork","low hum","wet stone"]},
  {name := "First echo", seconds := 15, role := .teach, skill := "walk through an echo", strain := 2, reward := "the far side",
    art := ["blue ring","amber ring","chord"]},
  {name := "High lamp", seconds := 12, role := .test, skill := "walk through an echo", strain := 3, reward := "a note of the keeper",
    story := "The keeper fell and did not get slower.", art := ["lamp","note"]},
  {name := "Look into the yard", seconds := 15, role := .rest, strain := 2, art := ["wind","long drop"]},
  {name := "Fall and fly", seconds := 30, role := .teach, skill := "turn a fall into a flight", strain := 5, reward := "the far ledge",
    art := ["rush of air","ring","landing"]},
  {name := "Quiet stairs", seconds := 15, role := .rest, strain := 2, art := ["drops of water"]},
  {name := "Crate and plate", seconds := 40, role := .twist, skill := "walk through an echo", strain := 5, reward := "an open door",
    art := ["crate","plate click","door"]},
  {name := "Last tower", seconds := 30, role := .test, skill := "turn a fall into a flight", strain := 7, reward := "the sky",
    story := "The observatory looks at the sea and not at the stars.", art := ["tower","dawn","choir"]}]}
def measures : List Flow.Measure := [
  {beat := "First echo", best := solve? (toward west (gap (echoes west east)))},
  {beat := "High lamp", best := solve? (toward east ledge)},
  {beat := "Fall and fly", best := flight 8},
  {beat := "Crate and plate", best := solve? vault carrying},
  {beat := "Last tower", best := flight 10}]

def brief : List (Brief Nat) := [
  ⟨1,"Rooms",[``rooms],[
    .sample "The solids are valid" (rooms.all (·.issues == []))]⟩,
  ⟨2,"Player",[``runner],[
    .sample "A jump covers less than a third of the first gap" (2*runner.jump/18*runner.speed < 13/3),
    .review "Measure the speed and the jump in the engine. Then correct the numbers."]⟩,
  ⟨3,"Walk",[``solutions,``gap,``ledge],[
    .sample "Only the two panels at the floor solve the first room" (solutions (gap ·) [west,east,lamp] == [("west","east")]),
    .sample "The lamp leads up to its ledge" ((solve? (toward east ledge)).isSome)]⟩,
  ⟨4,"Fall",[``solutions,``fling],[
    .sample "Only the yard and the high panel solve the second room" (solutions (fling 8 ·) (wellPanels 8) == [("yard","high")]),
    .sample "The search finds no way from a tower of one meter" (solutions (fling 1 ·) (wellPanels 1) == []),
    .review "Watch whether a new player looks down before the player looks for a bridge."]⟩,
  ⟨5,"Echoes are needed",[``gapShut,``flingShut],[
    .sample "Nobody crosses the first two rooms without echoes" (gapShut == .proved && flingShut == .proved)]⟩,
  ⟨6,"Crate",[``vault,``door,``crate],[
    .sample "The crate on the plate opens the way" ((solve? vault carrying).isSome),
    .sample "A player who leaves the crate finds the door shut" ((solve? vault bare).isNone),
    .sample "A door as wide as the floor lets the player jump around it" ((solve? (vault side 6) bare).isSome),
    .sample "A panel behind the door would make the crate useless" ((solve? leaky).isSome)]⟩,
  ⟨7,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty),
    .review "Play the rooms with a new player. Record the time to the first correct idea in each room."]⟩]

/-! ## Aims. No person has played these rooms yet, so no aim is confirmed. -/

def version : String := Brief.version (gap,fling,vault)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Reads each room from its entrance.",[],[]⟩,
  ⟨2,"Trusts the body after two jumps.",[.limit "A jump covers less than a third of the first gap" (.derived [``runner] "The player must see that a jump does not help.")],[]⟩,
  ⟨3,"Discovers that two walls are one door.",[.limit "Only the two panels at the floor solve the first room" fit,
    .limit "The lamp leads up to its ledge" (.derived [``ledge] "The room needs an end.")],[]⟩,
  ⟨4,"Finds the idea to fall on purpose.",[
    .limit "Only the yard and the high panel solve the second room" fit,.limit "The search finds no way from a tower of one meter" fit],[]⟩,
  ⟨5,"Never wonders whether the fork was needed.",[
    .limit "Nobody crosses the first two rooms without echoes" (.derived [``gap,``fling] "A way without echoes would skip the lesson.")],[]⟩,
  ⟨6,"Sees that things travel too.",[
    .limit "The crate on the plate opens the way" (.derived [``vault] "The room needs an end."),
    .limit "A player who leaves the crate finds the door shut" (.derived [``door] "The crate must matter."),
    .limit "A door as wide as the floor lets the player jump around it" fit,
    .limit "A panel behind the door would make the crate useless" fit],[]⟩,
  ⟨7,"Learns one idea at a time and rests between them.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 7) rows
  guardBriefSamples rows ``brief (tries := 200) (tools := [``solutions,``solve?,``toward,``flight,``pairs,``echoes,``measures,``carrying,``steer,``bare])
    -- A changed tower makes the search slow, so this row names its own broken room: from eight meters a way exists.
    (broken := [("The search finds no way from a tower of one meter",solutions (fling 8 ·) (wellPanels 8) == [])])
  guardBriefMap rows (Brief.MapTopic.chambers ++ Brief.MapTopic.direction) [("Solids",[1]),("Player body",[2]),("Complete run",[3,4,6]),
    ("Every placement",[3,4]),("Needed device",[5]),("Lessons in order",[7]),("Flow of play",[7])]
  guardBriefFlow aims 7 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 7)
end GamelibTest.EchoLocks
