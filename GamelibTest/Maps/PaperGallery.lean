import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Paper Gallery | Five dark rooms with a hunter

The player wakes in a workshop and learns to run from a slow paper dog and to hide from a paper crane.
Then the player needs the key from the north room. A paper statue walks in the east room, which holds
the exit. The player can slip into a closet.

Lengths are meters. The first axis points east, the second north and the third up.
-/
namespace GamelibTest.PaperGallery
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)

/-- Walls are three meters high and 0.3 meters thick. -/
def across (name : String) (x0 x1 y : Float) : Solid := box name ⟨(x0+x1)/2,y,1.5⟩ ⟨x1-x0,0.3,3⟩
def along (name : String) (x y0 y1 : Float) : Solid := box name ⟨x,(y0+y1)/2,1.5⟩ ⟨0.3,y1-y0,3⟩

/-! ## Rooms -/

/-- The exit door disappears when the player takes the key. The screen hides the way into the closet. -/
def rooms (screen : Float := 5) : List Solid := [
  box "floor" ⟨6,8,-0.5⟩ ⟨48,20,1⟩,
  -- The workshop lies in the northwest and the store in the southwest. A curtain hides a corner of the store.
  across "workshop north wall" (-16) 0 16,along "far west wall" (-16) 0 16,across "store south wall" (-16) 0 0,
  across "workshop wall west" (-16) (-15) 8,across "workshop wall east" (-13) 0 8,across "curtain" (-16) (-11) 2.2,
  across "south wall" 0 24 0,across "north wall" 0 24 16,along "west wall south" 0 0 5,along "west wall north" 0 7 16,
  along "exit wall south" 24 0 11,along "exit wall north" 24 13 16,
  across "inner wall west" 0 5 8,across "inner wall east" 7 12 8,
  along "gallery wall south" 12 0 3,along "gallery wall middle" 12 5 11,along "gallery wall north" 12 13 16,
  {name := "plinth south", shape := .cylinder 1 2.5, at_ := ⟨18,5,1.25⟩},
  {name := "plinth north", shape := .cylinder 1 2.5, at_ := ⟨18,11,1.25⟩}] ++
  [{box "exit door" ⟨24,12,1.5⟩ ⟨0.3,2,3⟩ with needs := ["key"]},
    {name := "key", shape := .ball 0.2, at_ := ⟨3,13,0.8⟩, kind := .item},
    {name := "drawing", shape := .ball 0.2, at_ := ⟨-15,1.2,0.8⟩, kind := .item}] ++
  [across "closet screen" 0 screen 2.2]
def runner : Runner := {speed := 4, jump := 4}
def gallery (screen : Float := 5) : Trek :=
  {level := {solids := (rooms screen).toArray, runner}}

/-- The player wakes at `bed` and comes to `wake` after the two lessons. -/
def bed : Vec := ⟨-6,12,0⟩
def store : Vec := ⟨-14,6.5,0⟩
def niche : Zone := ⟨⟨-15,1,1⟩,⟨2,2,2.5⟩⟩
def wake : Vec := ⟨3,4,0⟩
def key : Vec := ⟨3,13,0⟩
def closet : Zone := ⟨⟨1,1,1⟩,⟨2,2,2.5⟩⟩
def exit_ : Vec := ⟨26,12,0⟩

/-! ## Hunter -/
def player : Fighter := {health := 5, damage := 0, speed := 4}
/-- The statue is faster than the player. Each touch tears one petal of five. -/
def statue (lose : Float := 5) : Foe := {
  patrol := {stops := #[⟨14,2,0⟩,⟨22,2,0⟩,⟨22,8,0⟩,⟨14,8,0⟩], period := 20, range := 12}
  fighter := {health := 99, damage := 1, reach := 1.2, windup := 0.3, recover := 1, speed := 4.6}, lose, leash := 40}

/-- A paper dog is slower than the player. It sleeps at the east wall and tears one petal with a touch. -/
def dog : Foe := {
  patrol := {stops := #[⟨-1.5,12,0⟩,⟨-1.5,12.5,0⟩], period := 4, range := 14, cone := 180}, leash := 12
  fighter := {health := 99, damage := 1, reach := 1.2, windup := 0.6, recover := 1.5, speed := 2.6}}
/-- A paper crane walks to the door of the store and back. It gives up soon. -/
def crane : Foe := {
  patrol := {stops := #[⟨-3,6,0⟩,⟨-10,6,0⟩,⟨-3,6,0⟩,⟨-3,1.5,0⟩], period := 24, range := 6, cone := 60}, lose := 2, leash := 14
  fighter := {health := 99, damage := 1, reach := 1.6, windup := 0.3, recover := 1.5, speed := 3.4}}
def lesson (hunter : Foe) (start : Vec) (stops : List (Vec × Float)) : Clash :=
  (gallery).clash player [hunter] start (.visit stops) 60 1 [] [niche]
/-- Run from the dog through the door of the workshop, after some seconds. -/
def runAway (late : Float) : Clash := lesson dog bed [(bed,late),(store,0)]
/-- Walk to a first place, hide behind the curtain for some seconds and leave the store. The first place is next to the curtain, away
from the crane. -/
def hideAway (time : Float) (first : Vec := ⟨-14,3.5,0⟩) : Clash := lesson crane store [(first,0),(⟨-15,1,0⟩,time),(wake,0)]
/-- The middle of the store. The way to the curtain is as long as the one along the curtain. -/
def middle : Vec := ⟨-10,6.5,0⟩

/-- Walk to the places in order and wait at each of them. -/
def play (stops : List (Vec × Float)) (hunters : List Foe := [statue]) (screen : Float := 5) : Clash :=
  (gallery screen).clash player hunters wake (.visit stops) 90 1 [] [closet]
/-- The key turns for three seconds. -/
def unlock : List (Vec × Float) := [(⟨23,12,0⟩,3),(exit_,0)]
def direct : Clash := play ((key,1) :: unlock)
/-- Take the key, step into the gallery, hide in the closet for some seconds and leave through the
north room. -/
def lure (time : Float) : List (Vec × Float) := [(key,1),(⟨14,12,0⟩,0),(⟨1,1,0⟩,time),(⟨9,12,0⟩,0)] ++ unlock
/-- Places that the player can reach on foot from the start. -/
def reached (locked : Bool) : List Bool :=
  let level := (gallery).level
  let map := nav (if locked then level else level.without ["key"]) wake 40
  [key,⟨18,8,0⟩,⟨1,1,0⟩,exit_].map fun p => map.floor.contains (map.key p)
def unhurt (c : Clash) : Bool := c.won && c.health == player.health

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Wake in the workshop", seconds := 15, role := .story, strain := 1,
    story := "The player wakes in a dark gallery and does not know why.",
    art := ["dark room","paper rustle"]},
  {name := "Paper dog", seconds := 10, role := .teach, skill := "run from a hunter", strain := 3,
    art := ["paper dog","soft paws"]},
  {name := "Crane at the store", seconds := 30, role := .teach, skill := "hide", strain := 4, reward := "a torn drawing",
    story := "Somebody drew the player as a paper figure.",
    art := ["paper crane","curtain","drawing"]},
  {name := "Key in the north room", seconds := 10, role := .rest, strain := 2, reward := "a key",
    art := ["key","clink"]},
  {name := "First sight of the statue", seconds := 5, role := .test, skill := "run from a hunter", strain := 6,
    story := "A paper statue walks alone.",
    art := ["statue","paper steps","sting"]},
  {name := "Closet", seconds := 20, role := .test, skill := "hide", strain := 7,
    art := ["closet","breath","slow steps"]},
  {name := "Exit door", seconds := 15, role := .test, skill := "run from a hunter", strain := 8, reward := "the way out",
    art := ["lock","door","silence"]}]}

/-- The known way in parts. The times of its beginnings give the time of each part. -/
def measures : List Flow.Measure :=
  let way := lure 10
  let time (n : Nat) : Float := (play (way.take n)).time
  [{beat := "Paper dog", best := some (runAway 0).time},{beat := "Crane at the store", best := some (hideAway 16).time},
    {beat := "Key in the north room", best := some (time 1)},{beat := "First sight of the statue", best := some (time 2 - time 1)},
    {beat := "Closet", best := some (time 3 - time 2)},{beat := "Exit door", best := some (time way.length - time 3)}]

def brief : List (Brief Nat) := [
  ⟨1,"Rooms",[``gallery,``rooms],[
    .sample "The solids are valid" ((gallery).level.issues == [])]⟩,
  ⟨2,"Exit door",[``reached],[
    .sample "The locked door closes only the exit" (reached true == [true,true,true,false]),
    .sample "A player who forgets the key does not get out" (!(play unlock []).won),
    .sample "The key opens the way out" (reached false == [true,true,true,true])]⟩,
  ⟨3,"Movement and health",[``player,``runner],[
    .sample "The statue is faster than the player" (player.speed < (statue).fighter.speed),
    .review "Measure the walking speed and the length of a touch in the engine. Then correct the numbers."]⟩,
  ⟨4,"Way without the statue",[``play,``unlock],[
    .sample "The player takes the key and leaves in twenty seconds"
      (let c := play ((key,1) :: unlock) []; unhurt c && c.time < 20)]⟩,
  ⟨5,"Statue",[``statue,``direct],[
    .sample "The statue notices a player who runs to the exit and hurts this player"
      (direct.chased != [] && direct.health < player.health && direct.won)]⟩,
  ⟨6,"Closet",[``closet,``lure],[
    .sample "The statue gives up, and a patient player leaves unhurt"
      ([17,20].all fun time => let c := play (lure time); c.chased != [] && c.lost == 1 && unhurt c),
    .sample "A player who leaves after eight seconds is hurt" (!unhurt (play (lure 8))),
    .sample "A short screen shows the player to the statue" ((play (lure 17) [statue] 2).health == 0),
    .review "Test whether new players find the closet. Let them hear the steps of the statue."]⟩,
  ⟨7,"Two lessons",[``dog,``crane,``runAway,``hideAway],[
    .sample "A player who runs from the dog at once keeps all petals" (unhurt (runAway 0) && (runAway 0).chased != []),
    .sample "A player who waits for ten seconds still has a petal" (let c := runAway 10; c.won && 0 < c.health && c.health < 5),
    .sample "The crane tears one petal of a player who does not hide" (let c := lesson crane store [(wake,0)]; c.won && c.health == 4),
    .sample "The crane does not see a player who walks along the curtain and waits behind it until the crane turns"
      ([16,17,18].all fun time => let c := hideAway time; c.chased == [] && unhurt c),
    .sample "The crane sees a player who leaves the curtain too early" ([6,8,10,12].all fun time => (hideAway time).chased != []),
    .sample "The crane sees a player who crosses the middle of the store" ((hideAway 16 middle).chased != []),
    .review "Watch whether a new player tries the curtain before the crane comes."]⟩,
  ⟨8,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty),
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (gallery,dog,crane,statue,player)
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Remembers five rooms after one walk.",[],[]⟩,
  ⟨2,"Connects the key with the door.",[
    .limit "A player who forgets the key does not get out" (.derived [``rooms] "The key must matter."),
    .limit "The key opens the way out" (.derived [``rooms] "The scene needs an end.")],[]⟩,
  ⟨3,"Knows that running is not enough.",[
    .limit "The statue is faster than the player" (.derived [``statue,``player] "A slower hunter gives no reason to hide.")],[]⟩,
  ⟨4,"Learns the way before the danger.",[],[]⟩,
  ⟨5,"Is frightened by the first steps.",[
    .limit "The statue notices a player who runs to the exit and hurts this player" (.derived [``statue] "The direct way must feel dangerous.")],[]⟩,
  ⟨6,"Holds the breath in the closet.",[
    .limit "The statue gives up, and a patient player leaves unhurt" fit,
    .limit "A player who leaves after eight seconds is hurt" fit,
    .limit "A short screen shows the player to the statue" fit],[]⟩,
  ⟨7,"Learns to run and to hide where a mistake is cheap.",[
    .limit "A player who runs from the dog at once keeps all petals" (.derived [``dog,``player] "The dog is slower than the player."),
    .limit "A player who waits for ten seconds still has a petal" fit,
    .limit "The crane tears one petal of a player who does not hide" (.derived [``crane] "A harmless crane gives no reason to hide."),
    .limit "The crane does not see a player who walks along the curtain and waits behind it until the crane turns" fit,
    .limit "The crane sees a player who leaves the curtain too early" fit,
    .limit "The crane sees a player who crosses the middle of the store" fit],[]⟩,
  ⟨8,"Always knows a next wish and gets a rest after each peak.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 8) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``play,``measures])
  guardBriefMap rows (Brief.MapTopic.scene ++ Brief.MapTopic.direction) [("Flow of play",[8]),("Rooms",[1]),("Doors",[2]),("Player",[3]),("Way through",[4]),
    ("Hunter",[5,7]),("Hiding places",[6,7])]
  guardBriefFlow aims 8 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 8)
end GamelibTest.PaperGallery
