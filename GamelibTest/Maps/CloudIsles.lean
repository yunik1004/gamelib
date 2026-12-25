import Gamelib.Space.Blockout.Limits
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Cloud Isles | A world map and five side-view courses

The player relights the lanterns of a chain of islands. Every course teaches one use of
clouds: the player can jump up through a cloud and stand on it.

Lengths are meters. The first axis points to the goal and the third up. The camera shows both.
-/
namespace GamelibTest.CloudIsles
open Gamelib Blockout Gamelib.DesignDoc

/-! ## Parts of a course. The camera shows the first and the third axis. -/

def box (name : String) (x0 x1 z0 z1 : Float) : Solid :=
  {name, shape := .box ⟨x1-x0,4,z1-z0⟩, at_ := ⟨(x0+x1)/2,0,(z0+z1)/2⟩}
/-- Ground whose top lies at `z`. -/
def ground (name : String) (x0 x1 : Float) (z : Float := 0) : Solid := box name x0 x1 (z-3) z
/-- The top of a cloud lies at `z`. -/
def cloud (name : String) (x z : Float) (wide : Float := 3) : Solid :=
  {box name (x-wide/2) (x+wide/2) (z-0.3) z with kind := .cloud}
def spikes (name : String) (x0 x1 z : Float) : Solid := {box name x0 x1 (z-0.4) z with hurts := true}
def item (name : String) (x z : Float) (armor : Nat := 0) : Solid :=
  {name, shape := .ball 0.3, at_ := ⟨x,0,z⟩, kind := .item armor}
/-- An enemy that walks `far` meters and returns. A stomp removes it. -/
def beetle (name : String) (x z far : Float) (period : Float := 6) : Solid :=
  {name, shape := .ball 0.45, at_ := ⟨x,0,z+0.45⟩, drive := .path #[{},⟨far,0,0⟩] period, launch := 8, hurts := true}
/-- An enemy with spikes on its back. It flies up and down. -/
def wasp (name : String) (x z : Float) (period : Float) : Solid :=
  {name, shape := .ball 0.45, at_ := ⟨x,0,z⟩, drive := .path #[{},⟨0,0,1.5⟩] period, hurts := true}
/-- A player below this height returns to the last mark. All spikes lie deeper, so no pit holds a player. -/
def pit : Float := -1.4
def hero : Runner := {speed := 7, jump := 9, height := 1.4}
def level (solids : List Solid) (pools : List Zone := []) : Blockout :=
  {solids := solids.toArray, runner := hero, floor := pit, pools}

/-! ## Cloud Steps: safe clouds, a gap, spikes with a secret ledge and a spiked wall -/

def cloudSteps (clouds secret : Bool := true) : Blockout := level (
  [ground "meadow" (-4) 24,ground "island" 44 52,ground "shore" 82 100,spikes "thorns" 52 82 (-2),
    box "wall" 90 91.5 0 3.4,ground "end" 100 112] ++
  (if clouds then [cloud "low" 10 1.8 4,cloud "high" 16 3.6 4,cloud "gap 1" 28 1 4,cloud "gap 2" 34 1.8,cloud "gap 3" 40 1.2,
    cloud "step 1" 56 1,cloud "step 2" 62 2,cloud "step 3" 68 2,cloud "step 4" 74 1.5,cloud "last" 87 1.7] else []) ++ [item "star 1" 16 4.4,item "star 2" 48 0.8] ++
  if secret then [cloud "stair" 71 3.9 2.4,cloud "ledge" 75 5.6 4] else [])
def stepsRun (clouds secret : Bool := true) : Trail := {
  level := cloudSteps clouds secret, start := ⟨0,0,0⟩
  marks := [⟨28,0,1⟩,⟨34,0,1.8⟩,⟨40,0,1.2⟩,⟨48,0,0⟩,⟨56,0,1⟩,⟨62,0,2⟩,⟨68,0,2⟩,⟨74,0,1.5⟩,⟨84,0,0⟩,⟨87,0,1.7⟩,⟨95,0,0⟩]
  finish := ⟨⟨107,0,1⟩,⟨6,4,3⟩⟩ }
def secretRun : Trail := {(stepsRun) with
  marks := [⟨28,0,1⟩,⟨34,0,1.8⟩,⟨40,0,1.2⟩,⟨48,0,0⟩,⟨56,0,1⟩,⟨62,0,2⟩,⟨68,0,2⟩,⟨71,0,3.9⟩], finish := ⟨⟨75.5,0,6.4⟩,⟨2,4,2⟩⟩}

/-! ## Bell Tower: a climb. A fall costs height and no life. -/

def towerClouds : List (Float × Float) := [(-3,1.8),(1,3.6),(4,5.4),(0,7.2),(-4,9),(-1,10.8),(3,12.6)]
def bellTower (count : Nat := 7) : Blockout := level (
  [ground "yard" (-7) 7,box "west wall" (-8) (-7) (-3) 24,box "east wall" 7 8 (-3) 24,{cloud "belfry" (-1) 14.4 6 with kind := .block, at_ := ⟨-3,0,14.25⟩}] ++
  (towerClouds.take count).zipIdx.map fun ((x,z),k) => cloud s!"cloud {k}" x z 2.6)
def towerRun (count : Nat := 7) : Trail := {
  level := bellTower count, start := ⟨-5,0,0⟩, near := 1.2
  marks := towerClouds.map fun (x,z) => ⟨x,0,z⟩, finish := ⟨⟨-3.5,0,15.2⟩,⟨4,4,2⟩⟩ }

/-! ## Sunken Garden: a first spring, a bee and a heart, a spring before a wall, dives under two reefs and a vine

The first spring stands on a lawn without an end, and the pool has a floor. So nobody can fall at a lesson. -/

def gardenPool : Zone := ⟨⟨60,0,-4⟩,⟨40,4,8⟩⟩
def sunkenGarden (spring vine bee : Bool := true) : Blockout := {level ([
  ground "lawn" (-26) 12,{box "first spring" (-14) (-12) 0 0.3 with launch := 14},box "terrace" (-11.5) (-5) (-3) 3.4,
  box "bank" 20 32 (-12) 0,box "wall" 32 40 (-12) 6.5,cloud "bridge" 16 0 4,
  item "heart" 14 4.6 1,
  box "pool floor" 38 82 (-9) (-8),box "reef" 48 52 (-5) 12,box "wide reef" 64 69 (-5) 12,box "pool end" 80 94 (-9) 4] ++
  (if bee then [beetle "bee" 14 1 0 4] else []) ++
  (if spring then [{box "spring" 28.5 30.5 0 0.3 with launch := 17}] else []) ++
  if vine then [{name := "vine", shape := .cylinder 0.2 10, at_ := ⟨79.5,0,0⟩, kind := .vine}] else []) [gardenPool] with floor := -12}
def gardenRun (spring vine : Bool := true) (heart : Bool := false) (bee : Bool := true) : Trail := {
  level := sunkenGarden spring vine bee, start := ⟨-22,0,0⟩, near := 1.5
  marks := [⟨-8,0,3.4⟩] ++ (if heart then [⟨14,0,2⟩] else []) ++ [⟨24,0,0⟩,⟨29.5,0,0.3⟩,⟨36,0,6.5⟩,⟨45,0,-7⟩,⟨54,0,-7⟩,⟨61,0,-7⟩,⟨74,0,-7⟩,⟨79,0,0⟩]
  finish := ⟨⟨87,0,5⟩,⟨8,4,3⟩⟩, takes := if heart then ["heart"] else [] }

/-! ## Moth Hollow: one beetle on open ground, then beetles and spikes under a low roof -/

def mothHollow (beetles : Bool := true) : Blockout := level (
  [ground "cave" (-24) 12,ground "mid 1" 15 26,ground "mid 2" 29 40,ground "end" 43 56,box "roof" 8 47 2.6 6,
    spikes "pit 1" 12 15 (-1.5),spikes "pit 2" 26 29 (-1.5),spikes "pit 3" 40 43 (-1.5)] ++
  if beetles then [beetle "first beetle" (-12) 0 1 8,beetle "beetle 1" 18 0 6 5,beetle "beetle 2" 32 0 6 5] else [])
def hollowRun (beetles : Bool := true) : Trail := {
  level := mothHollow beetles, start := ⟨-20,0,0⟩, marks := [⟨-3,0,0⟩,⟨17,0,0⟩,⟨31,0,0⟩,⟨45,0,0⟩], finish := ⟨⟨52,0,1⟩,⟨6,4,3⟩⟩ }

/-! ## Lantern Gate: a skiff over a shallow ditch, a ferry over a wide gap, wasps over the pier and a lift -/

/-- The wasps stay far from the lift, because a jump from a rising wasp goes high. -/
def lanternGate (ferry lift wasps : Bool := true) : Blockout := level (
  [ground "quay" (-34) (-21),ground "ditch" (-21) (-8) (-1),ground "dock" (-8) 10,ground "pier" 32 57,ground "gate" 63 75 9,
    {box "skiff" (-19.8) (-16.3) (-0.3) 0 with drive := .path #[{},⟨7.1,0,0⟩] 10},item "star" 55 0.8] ++
  (if ferry then [{box "ferry" 10.5 14.5 (-0.4) 0 with drive := .path #[{},⟨0.5,0,0⟩,⟨17,0,0⟩,⟨16.5,0,0⟩] 20}] else []) ++
  (if lift then [{cloud "lift" 60 0 4 with drive := .path #[{},⟨0,0,0.5⟩,⟨0,0,9⟩,⟨0,0,8.5⟩] 16}] else []) ++
  if wasps then [wasp "wasp 1" 37 0.95 2.4,wasp "wasp 2" 42 0.95 3] else [])
/-- No mark lies on the lift, because a player who returns there can find nothing below. -/
def gateRun (ferry lift wasps : Bool := true) : Trail := {
  level := lanternGate ferry lift wasps, start := ⟨-28,0,0⟩
  marks := [⟨-5,0,0⟩,⟨8,0,0⟩,⟨34,0,0⟩,⟨55,0,0⟩], finish := ⟨⟨69,0,10⟩,⟨8,4,3⟩⟩ }

def hunt : Hunt := {width := 24, hold := 6, angles := [0,180], decisions := 260}
def best (t : Trail) : Option Float := t.best? hunt
/-- The part of a side view between `x0` and `x1` below `z1`. Small cells give a finer proof. -/
def part (x0 x1 z1 : Float) (z0 : Float := -2) (cell : Float := 0.75) : Region := {low := ⟨x0,0,z0⟩, high := ⟨x1,0,z1⟩, cell}
/-- Run to the right without a jump, `late` steps after the start of the clock. -/
def rush (t : Trail) (x time : Float) (late : Nat) : Player :=
  let t := {t with start := ⟨x,0,0⟩}
  (t.replay [⟨{move := ⟨1,0,0⟩},(time/t.level.tick).round.toUInt64.toNat⟩] (t.begin_ late)).player
/-- How many starts lead to a hit. The starts lie a quarter of a second apart. -/
def hitsAt (t : Trail) (x time : Float) (count : Nat) : Nat :=
  ((List.range count).filter fun k => 0 < (rush t x time (10*k)).hits).length
/-- Bots that look ahead in 30 of 100 decisions. -/
def novices (beetles : Bool := true) (seed : Nat := 1) : Race := ((hollowRun beetles).between 1 5).race ((List.range 10).map fun i =>
  {start := ⟨-3+0.5*i.toFloat,0,0⟩, skill := 30, aim := 0, patient := true}) 60 seed
/-- One race can lie on the limit by chance, so the samples read four races. -/
def noviceRaces (beetles : Bool := true) : List Race :=
  ((List.range' 1 4).map fun seed => Task.spawn fun _ => novices beetles seed).map Task.get

/-! ## World map

A course opens the next one through its goal. The secret exit opens another way to the gate. -/

inductive Isle where | dock | clouds | tower | hollow | gate | garden | lighthouse
  deriving DecidableEq, Repr, Hashable
inductive Exit where | cloudGoal | cloudSecret | towerGoal | hollowGoal | gateGoal | gardenGoal
  deriving DecidableEq, Repr, Hashable
open Isle Exit

/-- Give an exit to the world map only if the search finds a run to it. -/
def exits : List (AreaMap.Find Isle Exit) :=
  [(clouds,cloudGoal,stepsRun),(clouds,cloudSecret,secretRun),(tower,towerGoal,towerRun),
    (hollow,hollowGoal,hollowRun),(gate,gateGoal,gateRun),(garden,gardenGoal,gardenRun)].filterMap
      fun (isle,exit,trail) => (best trail).map fun _ => ⟨isle,exit,[],[]⟩

def world : AreaMap Isle Exit := {
  places := [dock,clouds,tower,hollow,gate,garden,lighthouse]
  doors := AreaMap.both dock clouds ++ AreaMap.both clouds tower [cloudGoal] ++
    AreaMap.both clouds hollow [cloudSecret] ++ AreaMap.both tower gate [towerGoal] ++
    AreaMap.both hollow gate [hollowGoal] ++ AreaMap.both gate garden [gateGoal] ++
    AreaMap.both garden lighthouse [gardenGoal]
  finds := exits }

def ended (s : AreaMap.Spot Isle Exit) := s.place == lighthouse

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Dark lanterns", seconds := 20, role := .story,
    story := "The lanterns of the island chain are dark, and the lighthouse is silent.",
    art := ["world map","dark lantern"]},
  {name := "Cloud Steps, safe clouds", seconds := 20, role := .teach, skill := "jump through a cloud", strain := 2, reward := "a star",
    art := ["cloud","star","soft landing sound"]},
  {name := "Cloud Steps, gap and spikes", seconds := 45, role := .test, skill := "jump through a cloud", strain := 5, reward := "a star",
    art := ["spikes","fall sound"]},
  {name := "Cloud Steps, spiked wall", seconds := 25, role := .twist, skill := "jump through a cloud", strain := 5, reward := "the first lantern",
    art := ["lit lantern","lantern chime"]},
  {name := "World map, way to the tower", seconds := 10, role := .rest, reward := "a new path",
    art := ["path that lights up"]},
  {name := "Bell Tower", seconds := 60, role := .test, skill := "jump through a cloud", strain := 4, reward := "the tower lantern",
    art := ["tower walls","bell"]},
  {name := "World map, way to the hollow", seconds := 10, role := .rest, reward := "a new path",
    story := "A lit lantern shows a path that nobody could see before.",
    art := ["path that lights up"]},
  {name := "Moth Hollow, first beetle", seconds := 10, role := .teach, skill := "stomp", strain := 3,
    art := ["beetle","stomp sound"]},
  {name := "Moth Hollow, low roof", seconds := 40, role := .test, skill := "stomp", strain := 6, reward := "the hollow lantern",
    art := ["beetle","low roof"]},
  {name := "World map, way to the gate", seconds := 10, role := .rest, reward := "a new path",
    art := ["path that lights up"]},
  {name := "Lantern Gate, skiff", seconds := 15, role := .teach, skill := "ferry", strain := 2,
    art := ["skiff","shallow ditch"]},
  {name := "Lantern Gate, ferry and pier", seconds := 45, role := .test, skill := "ferry", strain := 7, reward := "a star",
    art := ["ferry","wasp","pier"]},
  {name := "Lantern Gate, lift", seconds := 30, role := .twist, skill := "ferry", strain := 6, reward := "the gate lantern",
    art := ["lift","gate"]},
  {name := "World map, way to the garden", seconds := 10, role := .rest, reward := "a new path",
    art := ["path that lights up"]},
  {name := "Sunken Garden, first spring", seconds := 10, role := .teach, skill := "spring", strain := 1,
    art := ["spring","terrace"]},
  {name := "Sunken Garden, bee and wall", seconds := 30, role := .test, skill := "spring", strain := 4, reward := "a heart",
    art := ["bee","wall","heart"]},
  {name := "Sunken Garden, first reef", seconds := 20, role := .teach, skill := "dive", strain := 2,
    art := ["reef","water","bubbles"]},
  {name := "Sunken Garden, wide reef", seconds := 30, role := .test, skill := "dive", strain := 4, reward := "the light of the lighthouse",
    art := ["dark water","vine","great lantern","ending music"]}]}

/-- Times and falls of the search and of bots that play each part alone. -/
def measures : List Flow.Measure :=
  -- The longest beat has sixty seconds, so the bots get more than twice this time.
  let part (c : Trail) (beat : String) := c.measure beat hunt (time := 130)
  [part (stepsRun.between 0 1) "Cloud Steps, safe clouds",part (stepsRun.between 1 9) "Cloud Steps, gap and spikes",
  part (stepsRun.between 9 12) "Cloud Steps, spiked wall",part towerRun "Bell Tower",
  part (hollowRun.between 0 1) "Moth Hollow, first beetle",part (hollowRun.between 1 5) "Moth Hollow, low roof",
  part (gateRun.between 0 1) "Lantern Gate, skiff",part (gateRun.between 1 4) "Lantern Gate, ferry and pier",
  part (gateRun.between 4 5) "Lantern Gate, lift",
  part (gardenRun.between 0 1) "Sunken Garden, first spring",part (gardenRun.between 1 4) "Sunken Garden, bee and wall",
  part (gardenRun.between 4 6) "Sunken Garden, first reef",part (gardenRun.between 6 10) "Sunken Garden, wide reef"]

def brief : List (Brief Nat) := [
  ⟨1,"World map",[``world,``exits],[
    .sample "The search finds a run to every exit" (exits.length == 6 && world.issues == []),
    .sample "The lighthouse stays reachable after every choice"
      (match world.softlock dock ended 40 with | .safe _ => true | _ => false)]⟩,
  ⟨2,"Course solids",[``stepsRun,``cloudSteps],[
    .sample "The solids are valid"
      ([cloudSteps,bellTower,sunkenGarden,mothHollow,lanternGate].all (·.issues == []))]⟩,
  ⟨3,"Player body",[``hero],[
    .sample "A jump rises more than two meters" (2 < hero.jump*hero.jump/36),
    .review "Measure speed, jump height and swimming in the engine. Then correct the numbers and repeat the checks."]⟩,
  ⟨4,"Complete runs",[``stepsRun,``towerRun,``hunt],[
    .sample "Cloud Steps takes less than twenty seconds without a hit" ((best stepsRun).any (· < 20)),
    .sample "Nobody crosses the first gap without the clouds" ((stepsRun false).barred (part (-24) 40 7)),
    .sample "Without the upper clouds nobody gets out of the tower" ((towerRun 5).barred (part (-9) 9 20 (-2) 0.5))]⟩,
  ⟨5,"Marks and pits",[``pit,``stepsRun],[
    .sample "A player can wait at the marks on the ground"
      ((cloudSteps).keeps ⟨48,0,0⟩ 7 && (mothHollow).keeps ⟨17,0,0⟩ 7 && (sunkenGarden).keeps ⟨24,0,0⟩ 7 && (lanternGate).keeps ⟨34,0,0⟩ 7 &&
        (lanternGate).keeps ⟨55,0,0⟩ 7 && (lanternGate).keeps ⟨-5,0,0⟩ 7),
    .sample "All spikes lie below the height of a fall"
      ([cloudSteps,mothHollow].all fun g => g.solids.all fun s =>
        !(s.hurts && s.launch == 0) || s.at_.z + 0.2 < pit)]⟩,
  ⟨6,"New players in Moth Hollow",[``noviceRaces],[
    .sample "The beetles cost weak bots more hits"
      (((noviceRaces false).map (·.hits.length)).sum < ((noviceRaces).map (·.hits.length)).sum),
    .sample "Half of the weak bots finish within a minute"
      (20 ≤ ((noviceRaces).map (·.finished.length)).sum),
    .review "Count the falls of new players at each jump. A bot does not learn."]⟩,
  ⟨7,"Secret exit",[``secretRun,``world],[
    .sample "The search reaches the ledge above the thorns" ((best secretRun).isSome),
    .sample "The goal does not need the ledge" ((best (stepsRun true false)).isSome)]⟩,
  ⟨8,"Ferry and lift",[``lanternGate,``gateRun],[
    .sample "The search finds a run over the ferry and the lift" ((best gateRun).isSome),
    .sample "Nobody crosses the wide gap without the ferry" ((gateRun false).barred (part (-56) 30 7)),
    .sample "Nobody reaches the gate without the lift" ((gateRun true false).barred (part (-56) 85 16 (-2) 0.75))]⟩,
  ⟨9,"Beetles and wasps",[``beetle,``wasp,``hitsAt],[
    .sample "The beetle hits everybody who runs on without a jump"
      (hitsAt hollowRun 16 1.3 20 == 20 && hitsAt (hollowRun false) 16 1.3 20 == 0),
    .sample "The wasps let some runners pass and hit others"
      (let n := hitsAt gateRun 33 1.8 48; n < 48 && 24 < n),
    .review "Play the pier. Check that players see the wasps from the ferry and understand their spikes."]⟩,
  ⟨10,"Sunken Garden",[``sunkenGarden,``gardenRun],[
    .sample "A stomp on the bee leads to the heart" ((best (gardenRun true true true)).isSome),
    .sample "Without the bee the search does not reach the heart" ((best (gardenRun true true true false)).isNone),
    .sample "Nobody gets over the wall without the spring" ({gardenRun false with start := ⟨0,0,0⟩}.barred (part (-50) 41 14 (-12))),
    .sample "Without the vine nobody leaves the pool" ({gardenRun true false with start := ⟨45,0,-7⟩}.barred (part 33 100 10 (-12))),
    .review "Play the dive. Check that players see the way under the reef before they need it."]⟩,
  ⟨11,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts only the times of the ferry and the lift"
      (flow.clashes measures == [.slow "Lantern Gate, ferry and pier",.slow "Lantern Gate, lift"]),
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (stepsRun,towerRun,gardenRun,hollowRun,gateRun)
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def guess : Brief.Basis := .assumed "A round number of the designer. No measurement or reference supports it."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Feels a chain of small goals and picks the next island.",[
    .limit "The search finds a run to every exit" (.derived [``world,``exits] "The map promises each exit to the player."),
    .limit "The lighthouse stays reachable after every choice" (.derived [``world] "No choice may end the game.")],[]⟩,
  ⟨2,"Reads each course from its silhouette.",[
    .limit "The solids are valid" (.derived [``cloudSteps] "Each solid needs a positive size and a valid movement.")],[]⟩,
  ⟨3,"Trusts the jump after a few tries.",[.limit "A jump rises more than two meters" guess],[]⟩,
  ⟨4,"Sees a cloud as a way up and not as decoration.",[
    .limit "Cloud Steps takes less than twenty seconds without a hit" fit,
    .limit "Nobody crosses the first gap without the clouds" (.derived [``cloudSteps] "Clouds are the subject of the game."),
    .limit "Without the upper clouds nobody gets out of the tower" (.derived [``bellTower] "Clouds are the subject of the game.")],[]⟩,
  ⟨5,"Gets a fair second try.",[
    .limit "A player can wait at the marks on the ground" (.derived [``stepsRun] "A hit at the return is not the fault of the player."),
    .limit "All spikes lie below the height of a fall" (.derived [``pit] "A pit must not hold a player.")],[]⟩,
  ⟨6,"Fails because of a jump and never because of the map.",[
    .limit "The beetles cost weak bots more hits" fit,.limit "Half of the weak bots finish within a minute" fit],[]⟩,
  ⟨7,"Suspects a secret above the screen and is right.",[
    .limit "The search reaches the ledge above the thorns" (.derived [``world] "The map promises the secret exit."),
    .limit "The goal does not need the ledge" (.derived [``world] "A secret must stay a choice.")],[]⟩,
  ⟨8,"Waits, reads a rhythm and steps on.",[
    .limit "The search finds a run over the ferry and the lift" (.derived [``world] "The map promises the exit."),
    .limit "Nobody crosses the wide gap without the ferry" (.derived [``lanternGate] "The devices are the subject of this course."),
    .limit "Nobody reaches the gate without the lift" (.derived [``lanternGate] "The devices are the subject of this course.")],[]⟩,
  ⟨9,"Learns that an enemy can be a danger and a step.",[
    .limit "The beetle hits everybody who runs on without a jump" (.derived [``beetle] "An enemy that nobody notices is decoration."),
    .limit "The wasps let some runners pass and hit others" (.derived [``wasp] "A runner needs a fair moment, and a runner who ignores the wasps must notice them.")],[]⟩,
  ⟨10,"Tries a new tool in a calm place.",[
    .limit "A stomp on the bee leads to the heart" (.derived [``sunkenGarden] "The heart is the reward for the stomp."),
    .limit "Without the bee the search does not reach the heart" (.derived [``sunkenGarden] "The heart is the reward for the stomp."),
    .limit "Nobody gets over the wall without the spring" (.derived [``sunkenGarden] "The wall asks for the spring that the lawn has taught."),
    .limit "Without the vine nobody leaves the pool" (.derived [``sunkenGarden] "The vine is the way out after both dives.")],[]⟩,
  ⟨11,"Always knows a next wish and gets a rest after each peak.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 11) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``hunt,``best,``rush,``novices,``noviceRaces,``measures,``part])
  guardBriefMap rows (Brief.MapTopic.courses ++ Brief.MapTopic.blockout ++ Brief.MapTopic.direction) [
    ("World map",[1]),("Dead ends",[1,5]),("Optional route",[7]),("Solids",[2]),("Moving solids",[9]),("Player body",[3]),
    ("Complete run",[4,8,10]),("Checkpoints",[5]),("Crowd and hard places",[6]),("Flow of play",[11])]
  guardBriefFlow aims 11 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 11)
end GamelibTest.CloudIsles
