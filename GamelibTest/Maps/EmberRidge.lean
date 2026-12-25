import Gamelib.Space.Blockout.Limits
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Ember Ridge | A course with a shell, a feather and an animal

The player throws a shell at a beetle to open a gate, rides a goat over a high hedge and flies over a wide
canyon with a feather. Each toy first appears at a place where nobody can fall into a pit. The camera shows the first and the third axis. Lengths are meters.
-/
namespace GamelibTest.EmberRidge
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)


/-! ## Course -/

/-- A shell returns to its place every thirty seconds, so a player who wastes all shells is not stuck. -/
def shellAt (name : String) (x : Float) : Solid :=
  {name, shape := .ball 0.35, at_ := ⟨x,0,0.35⟩, drive := .free 5 30, toss := some 12}
/-- A thrown shell rolls on past the beetle, so spare shells lie between the mark and the beetle. -/
def shells : List Solid := [shellAt "first shell" (-32),shellAt "first spare" (-28),shellAt "shell" 8,shellAt "spare 1" 10,shellAt "spare 2" 12]
/-- The first beetle walks slowly in the open and guards a low fence. The grass has no pit, so a mistake costs only time. -/
def lesson : List Solid := [
  {name := "first beetle", shape := .ball 0.6, at_ := ⟨-22,0,0.6⟩, drive := .path #[{},⟨1,0,0⟩] 6,
    hurts := true, launch := 0.1},
  {box "fence" ⟨-14,0,2⟩ ⟨1,4,4⟩ with needs := ["first beetle"]}]
/-- The beetle guards the wall. The wall opens when the beetle is gone. -/
def beetle : Solid := {name := "beetle", shape := .ball 0.6, at_ := ⟨18,0,0.6⟩, hurts := true, launch := 0.1}
def wall : Solid := {box "wall" ⟨24,0,5⟩ ⟨1,4,10⟩ with needs := ["beetle"]}
/-- The roof stops a stomp, so only the shell reaches the beetle. -/
def roof : Solid := box "roof" ⟨18,0,2.2⟩ ⟨5,4,1.4⟩
def goat : Solid := {name := "goat", shape := .ball 0.5, at_ := ⟨30,0,0.6⟩, kind := .ride 1.3 1.7}
/-- The low hedge shows the jump of the goat. A miss costs nothing. -/
def lowHedge : Solid := box "low hedge" ⟨38,0,1.4⟩ ⟨1,4,2.8⟩
/-- A goat jumps over the hedge. A player on foot does not. The hedge has no thorns, because a hit throws the
player up and would help over it. -/
def hedge : Solid := box "hedge" ⟨52,0,2.4⟩ ⟨1,4,4.8⟩
def featherAt (name : String) (x time : Float) : Solid := {name, shape := .ball 0.3, at_ := ⟨x,0,0.8⟩, kind := .item 0 time}
def runner : Runner := {speed := 7, jump := 9, height := 1.4}
/-- A hollow of one meter depth lies after the first feather, so the first flight has a safe floor. `flight` is the
time of the second feather. The first one gives a third of it. -/
def ridge (toss goats : Bool := true) (flight : Float := 3) : Blockout where
  runner := runner
  floor := -4
  solids := ([box "meadow" ⟨10,0,-0.5⟩ ⟨104,4,1⟩] ++ lesson ++ [beetle,roof,wall,lowHedge,hedge,
    featherAt "first feather" 59.5 (flight/3),box "hollow" ⟨67,0,-1.5⟩ ⟨12,4,1⟩,box "brink" ⟨79,0,-0.5⟩ ⟨14,4,1⟩,
    featherAt "feather" 80 flight,box "far side" ⟨118,0,-0.5⟩ ⟨16,4,1⟩] ++ (if toss then shells else []) ++ if goats then [goat] else []).toArray
def trail (toss goats : Bool := true) (flight : Float := 3) : Trail where
  level := ridge toss goats flight
  start := ⟨-38,0,0⟩
  marks := [⟨-32,0,0⟩,⟨-8,0,0⟩,⟨8,0,0⟩,⟨30,0,0⟩,⟨42,0,0⟩,⟨55,0,0⟩,⟨75,0,0⟩,⟨80,0,0⟩]
  near := 1.2
  finish := ⟨⟨118,0,1⟩,⟨14,4,4⟩⟩

/-! ## Checks -/

/-- A width of 16 finds each part but not the whole course. -/
def hunt : Hunt := {width := 32, hold := 6, angles := [0,180], decisions := 400, carry := true}
def result (t : Trail) : Option Float := t.best? hunt
/-- The part of the course between `x0` and `x1` below `z1`. -/
def part (x0 x1 z1 cell : Float) : Region := {low := ⟨x0,0,-4⟩, high := ⟨x1,0,z1⟩, cell}

/-- One patient computer player on the whole course. Without `cast` it does not throw the shell. -/
def novice (skill : Nat) (cast : Bool := true) (seed : Nat := 1) : Race :=
  (trail).race [{start := (trail).start, skill, aim := 0, throws := cast, patient := true}] 90 seed

/-- More than half of 24 tries reach the goal, with eight seeds for each of three skills. -/
def mostFinish (cast : Bool) : Bool :=
  12 < ([40,60,80].flatMap fun skill => (List.range' 1 8).filter fun seed => (novice skill cast seed).finished.length == 1).length

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Old sign", seconds := 6, role := .story,
    story := "A sign tells that the ember lamp behind the canyon went out. The keeper left her toys on the way.",
    art := ["sign","dark lamp","wind"]},
  {name := "First shell", seconds := 10, role := .teach, skill := "throw a shell", strain := 2,
    art := ["shell","small beetle","fence","knock sound"]},
  {name := "Shell and beetle", seconds := 12, role := .test, skill := "throw a shell", strain := 4, reward := "an open gate",
    art := ["beetle","roof","gate"]},
  {name := "Low hedge", seconds := 6, role := .teach, skill := "ride the goat", strain := 1,
    art := ["goat","low hedge","bleat"]},
  {name := "Goat over the hedge", seconds := 6, role := .test, skill := "ride the goat", strain := 3,
    art := ["hedge"]},
  {name := "Flight over the hollow", seconds := 8, role := .teach, skill := "fly with a feather", strain := 1,
    art := ["feather","hollow","soft wind"]},
  {name := "Flight over the canyon", seconds := 12, role := .test, skill := "fly with a feather", strain := 6, reward := "the goal",
    art := ["canyon","wind","goal flag","lit lamp"]}]}

/-- Times and falls of the search and of bots that play each part alone. The goat waits before the low hedge, so the
part of the high hedge starts there. -/
def measures : List Flow.Measure :=
  let part (src dst : Nat) (beat : String) := ((trail).between src dst).measure beat hunt [40,60,80] 40
  [part 0 2 "First shell",part 2 4 "Shell and beetle",part 4 5 "Low hedge",part 4 6 "Goat over the hedge",
    part 6 7 "Flight over the hollow",part 7 9 "Flight over the canyon"]

def brief : List (Brief Nat) := [
  ⟨1,"Course solids",[``ridge],[.sample "The solids are valid" ((ridge).issues == [])]⟩,
  ⟨2,"Beetle, gate and hedge",[``beetle,``wall,``roof,``hedge,``lesson,``lowHedge],[
    .sample "The low hedge needs the goat too"
      (runner.jump*runner.jump/36 < 2.8 && 2.8 < (1.7*runner.jump)*(1.7*runner.jump)/36),
    .sample "The hedge is higher than a jump on foot and lower than a jump of the goat"
      (runner.jump*runner.jump/36 < 4.8 && 4.8 < (1.7*runner.jump)*(1.7*runner.jump)/36),
    .review "Show new players that the shell rolls on after a throw."]⟩,
  ⟨3,"Player body",[``runner],[
    .sample "A jump on foot reaches two meters" (2 < runner.jump*runner.jump/36),
    .review "Measure speed, jump, throw and flight in the engine. Then correct the numbers and repeat the checks."]⟩,
  ⟨4,"Complete run",[``trail,``hunt],[
    .sample "A run without a hit takes less than twenty-five seconds" ((result (trail)).any (· < 25)),
    .sample "Nobody gets over the wall while the beetle lives" (((trail false false).shut ["wall"]).barred (part (-60) 26 16 0.5)),
    .sample "Nobody gets over the hedge on foot" ((trail false false).barred (part (-60) 55 15 0.5)),
    .sample "Nobody crosses the canyon without the flight" ((trail false true 0).barred (part (-85) 116 24 1))]⟩,
  ⟨5,"Safe places",[``trail],[
    .sample "The start and every mark are safe" (((trail).start :: (trail).marks).all ((ridge).keeps · 7))]⟩,
  ⟨6,"New players",[``goat,``novice],[
    .sample "Bots of three skills finish the whole course in most of 24 tries"
      (mostFinish true),
    .sample "A bot that does not throw stays at the gate" ((novice 80 false).places.all (·.x < 24)),
    .review "Watch whether new players carry the shell."]⟩,
  ⟨7,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version trail
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees three toys in a row and wants to try each.",[],[]⟩,
  ⟨2,"Understands what each toy is for.",[
    .limit "The low hedge needs the goat too" (.derived [``lowHedge,``goat,``runner] "A lesson must need the toy that it shows."),
    .limit "The hedge is higher than a jump on foot and lower than a jump of the goat" (.derived [``hedge,``goat,``runner] "The hedge must need the goat.")],[]⟩,
  ⟨3,"Trusts the jump after a few tries.",[],[]⟩,
  ⟨4,"Feels stronger with each toy.",[
    .limit "Nobody gets over the wall while the beetle lives" (.derived [``trail] "The shell must be needed."),
    .limit "Nobody gets over the hedge on foot" (.derived [``trail] "The goat must be needed."),
    .limit "Nobody crosses the canyon without the flight" (.derived [``trail] "The feather must be needed."),
    .limit "A run without a hit takes less than twenty-five seconds" fit],[]⟩,
  ⟨5,"Gets a fair second try.",[
    .limit "The start and every mark are safe" (.derived [``trail] "A hit at the return is not the fault of the player.")],[]⟩,
  ⟨6,"Finds the use of the shell without a text.",[
    .limit "Bots of three skills finish the whole course in most of 24 tries" fit],
    ["A player who falls into the canyon returns without the feather and cannot cross it any more."]⟩,
  ⟨7,"Always knows a next wish and gets a rest after each peak.",[],[
    "'Shell and beetle' has less strain than 'Flight over the canyon' but causes more trouble in the simulation."]⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 7) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``novice,``measures])
    -- The 24 tries are too slow for many changes. Without a throw no bot may finish.
    (broken := [("Bots of three skills finish the whole course in most of 24 tries",mostFinish false)])
  guardBriefMap rows (Brief.MapTopic.blockout ++ Brief.MapTopic.direction) [("Flow of play",[7]),("Solids",[1]),("Moving solids",[2]),("Player body",[3]),
    ("Complete run",[4]),("Checkpoints",[5]),("Crowd and hard places",[6])]
  -- The aim lists no gap, so this check also requires that the simulation contradicts no time and no strain.
  guardBriefFlow aims 7 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 7)
end GamelibTest.EmberRidge
