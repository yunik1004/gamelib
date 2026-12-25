import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Timber Rush | A race over logs that really turn and roll

Twenty players cross three turning logs, pass a sweeper, balance on two seesaws and climb a ramp
while loose logs roll down. The first ones on the platform win. Before the race the players try a slow and low
copy of each device in a warm-up yard. The yard has ground under every device.

All lengths are meters. The first axis points to the finish, the second to the left and the third
up. The logs on the ramp have a weight and follow the physics of the level. Players tilt the seesaws.
-/
namespace GamelibTest.TimberRush
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)

def along : Vec := ⟨1,0,0⟩
def left : Vec := ⟨0,1,0⟩
def up : Vec := ⟨0,0,1⟩

/-! ## Solids -/

/-- A log across the way. It turns around its own axis and carries the player on its surface. -/
def turning (name : String) (x rate : Float) : Solid :=
  {name, shape := .cylinder 1.2 14, at_ := ⟨x,0,-1.2⟩, turns := [(along,90)], drive := .spin left rate}
/-- A plank that tilts up to `limit` degrees under the players. A spring brings it back. -/
def seesaw (name : String) (y limit : Float) (x : Float := 26.2) : Solid :=
  {name, shape := .box ⟨9,4,0.4⟩, at_ := ⟨x,y,-0.3⟩, drive := .hinge 400 left limit 60}
/-- A log of 250 kilograms. Every six seconds it starts again at the top of the ramp. -/
def loose (name : String) (y phase : Float) : Solid :=
  {name, shape := .cylinder 0.6 6, at_ := ⟨60,y,7.2⟩, turns := [(along,90)], drive := .free 250 6 phase}
/-- A beam that turns around the middle of the deck. -/
def sweeper : Solid :=
  {name := "sweeper", shape := .capsule 0.35 8, at_ := ⟨16,0,0.7⟩, turns := [(along,90)], drive := .spin up 100}

/-- The ramp rises by fifteen degrees. The loose logs fall into the ditch in front of it. -/
def timber (limit : Float := 12) (ditch : Float := 3) : Blockout where
  solids := #[box "start" ⟨-4,0,-0.5⟩ ⟨10,14,1⟩, turning "log 1" 3.2 (-40), turning "log 2" 6.4 40, turning "log 3" 9.6 (-40),
    box "deck" ⟨16,0,-0.5⟩ ⟨10,14,1⟩, sweeper, seesaw "right seesaw" (-4) limit, seesaw "left seesaw" 4 limit,
    box "landing" ⟨(68.4-ditch)/2,0,-0.5⟩ ⟨6.4-ditch,14,1⟩, {box "ramp" ⟨50,0,2.9⟩ ⟨26,14,1⟩ with turns := [(left,-15)]},
    box "platform" ⟨66,0,5.8⟩ ⟨8,14,1⟩, loose "loose log 1" (-3.5) 0, loose "loose log 2" 3.5 3]
def player : Runner := {}

/-- Marks lead around the sweeper. A player who falls returns to the last one. -/
def marks : List Vec := [⟨11.8,-5,0⟩,⟨20.5,-5,0⟩,⟨32.5,-4,0⟩,⟨39,0,0.4⟩,⟨62,0,6.3⟩]
def course (limit : Float := 12) (ditch : Float := 3) : Trail where
  level := {timber limit ditch with runner := player}
  start := ⟨-6,0,0⟩
  marks := marks
  finish := ⟨⟨67,0,7⟩,⟨5,14,3⟩⟩

/-! ## Warm-up yard -/

/-- Slow logs, a slow bar, a flat seesaw and one light log on a gentle ramp. The ground lies one meter below the
logs and the seesaw, so nobody falls out of the yard. A row of start numbers lies at the end. -/
def warmYard : Blockout where
  runner := player
  solids := #[box "gate" ⟨-1,0,-0.75⟩ ⟨6,14,1.5⟩, turning "slow log 1" 3.2 (-15), turning "slow log 2" 6.4 15,
    turning "slow log 3" 9.6 (-15), box "ground" ⟨17,0,-1.5⟩ ⟨42,14,1⟩, box "bar deck" ⟨16.4,0,-0.75⟩ ⟨11.2,14,1.5⟩,
    {name := "slow bar", shape := .capsule 0.25 8, at_ := ⟨16.4,0,0.5⟩, turns := [(along,90)], drive := .spin up 40},
    seesaw "low seesaw" 0 5 26.7, box "ramp foot" ⟨34.5,0,-0.75⟩ ⟨6,14,1.5⟩,
    {box "gentle ramp" ⟨42.4,0,-0.02⟩ ⟨12,14,1⟩ with turns := [(left,-5)]}, box "porch" ⟨51.2,0,0.51⟩ ⟨6,14,1⟩,
    {name := "light log", shape := .cylinder 0.3 4, at_ := ⟨46,0,1.3⟩, turns := [(along,90)], drive := .free 30 6}] ++
    ((List.range 10).map fun k => {name := s!"start number {k+1}", shape := .ball 0.4, at_ := ⟨51.5,1.3*k.toFloat-5.9,1.6⟩, kind := .item}).toArray
/-- One mark lies behind each device. -/
def warmUp : Trail where
  level := warmYard
  start := ⟨-2,0,0⟩
  marks := [⟨11.8,0,0⟩,⟨21,0,0⟩,⟨33,0,0⟩]
  finish := ⟨⟨51.5,0,2⟩,⟨2,14,3⟩⟩

/-! ## Runs and races -/

/-- Seconds of a run without a hit that an independent replay confirms. -/
def best (c : Trail) (steps : Nat := 0) : Option Float := c.best? {width := 8} steps
def bots (n : Nat) : List Bot := (List.range n).map fun i => {
  start := ⟨-8 + (i/8).toFloat*1.2,-5 + (i%8).toFloat*1.4,0⟩, delay := 10+i%7, skill := 60+2*i
  aim := (i%12).toFloat, lane := -1.5 + (i%4).toFloat}
/-- Players with a low skill for the yard. -/
def novices : List Bot := (List.range 8).map fun i => {
  start := ⟨-3,1.4*i.toFloat-5,0⟩, skill := 40+5*i, lane := -1.5+(i%4).toFloat}
def crowd (seed : Nat := 1) : Race := course.race (bots 20) 60 seed
/-- Falls between two distances from the start line. -/
def fallsIn (r : Race) (a b : Float) : Nat := (r.falls.filter fun p => a ≤ p.x && p.x < b).length
/-- One race can lie on the limit by chance, so this counts the falls of eight races. -/
def crowdPasses : Bool :=
  let races := ((List.range' 1 8).map fun seed => Task.spawn fun _ => crowd seed).map Task.get
  races.all (15 ≤ ·.finished.length) && (races.map (·.falls.length)).sum < 2 * (races.map (fallsIn · (-9) 11)).sum
/-- The ditch was missing. Loose logs rolled over the landing and the seesaws to the deck. -/
def noDitch : Blockout := (course 12 0.1).level
/-- Seconds in which a checkpoint stays safe. This covers two starts of each loose log. -/
def watch : Float := 12

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Slow logs", seconds := 10, role := .teach, skill := "balance on a log", strain := 3,
    art := ["slow log","soft grass"]},
  {name := "Slow bar", seconds := 6, role := .teach, skill := "jump a bar", strain := 1,
    art := ["slow bar"]},
  {name := "Low seesaw", seconds := 6, role := .teach, skill := "use weight", strain := 1,
    art := ["low seesaw","creak"]},
  {name := "Light log", seconds := 10, role := .teach, skill := "dodge rolling logs", strain := 2, reward := "a start number",
    art := ["light log","start numbers"]},
  {name := "Start line", seconds := 10, role := .story,
    story := "The old mill stands still. The first player on the platform may wake it.",
    art := ["starting gate","countdown","forest","mill"]},
  {name := "Three turning logs", seconds := 15, role := .test, skill := "balance on a log", strain := 6,
    art := ["turning log","wood creak","splash"]},
  {name := "Sweeper", seconds := 5, role := .test, skill := "jump a bar", strain := 4,
    art := ["sweeper","whoosh","hit sound"]},
  {name := "Two seesaws", seconds := 8, role := .test, skill := "use weight", strain := 4,
    art := ["seesaw","creak"]},
  {name := "Ramp with loose logs", seconds := 15, role := .test, skill := "dodge rolling logs", strain := 6, reward := "a place in the next round",
    art := ["rolling logs","rumble","cheer"]}]}

/-- Times and falls of the search and of bots that play each part alone. -/
def part (c : Trail) (src dst : Nat) (beat : String) : Flow.Measure := (c.between src dst).measure beat {} [40,60,80] 40
def measures : List Flow.Measure := [part warmUp 0 1 "Slow logs",part warmUp 1 2 "Slow bar",part warmUp 2 3 "Low seesaw",
  part warmUp 3 4 "Light log",part course 0 1 "Three turning logs",part course 1 2 "Sweeper",part course 2 3 "Two seesaws",
  part course 3 6 "Ramp with loose logs"]

def brief : List (Brief Nat) := [
  ⟨1,"Solids",[``timber,``warmYard],[
    .sample "The sizes, the names and the movements are valid" (course.level.issues == [] && warmYard.issues == []),
    .sample "The ramp rises by a quarter of its length and the player can walk on it"
      ((radians 15).tan < 0.27 && 15 < player.slope)]⟩,
  ⟨2,"Turning and rolling logs",[``turning,``loose,``seesaw,``sweeper],[
    .sample "The surface of a turning log is much slower than the player" (radians 40 * 1.2 < player.speed/6),
    .sample "The end of the sweeper is fast enough to knock a player down" (player.sturdy < radians 100 * 4),
    .sample "A player can jump onto a fully tilted seesaw"
      (4.5 * (radians 12).sin + 0.1 < player.jump*player.jump/(2*course.level.gravity)),
    .review "Compare the rolling logs in the engine. Contacts between many bodies differ between engines."]⟩,
  ⟨3,"Player body",[``player],[
    .sample "The jump lasts long enough for the ditch" (3 < player.speed*2*player.jump/course.level.gravity),
    .review "Measure speed, jump height and knocks in the engine. Then correct the numbers and repeat the checks."]⟩,
  ⟨4,"Complete run",[``course,``best],[
    .sample "A run without a hit takes less than twenty seconds" ((best course).any (· < 20))]⟩,
  ⟨5,"Checkpoints",[``marks,``noDitch,``warmUp],[
    .sample "Eight new players cross the warm-up yard without a fall or a hit"
      (let r := warmUp.race novices 30; r.finished.length == 8 && r.falls == [] && r.hits == []),
    .sample "Nothing reaches a player who waits at a checkpoint" (marks.all (course.level.keeps · watch)),
    .sample "Without the ditch loose logs hit two checkpoints"
      ((marks.filter fun m => !noDitch.keeps m watch).length == 2)]⟩,
  ⟨6,"Race of twenty players",[``crowd],[
    .sample "In eight races most players finish in a minute, and the turning logs cause more than half of the falls"
      crowdPasses,
    .review "Watch real players on the turning logs. Lower the rate if new players fall more than twice after the yard."]⟩,
  ⟨7,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (course,warmUp)
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees real wood with real weight.",[],[]⟩,
  ⟨2,"Understands each device before touching it.",[
    .limit "A player can jump onto a fully tilted seesaw" (.derived [``seesaw,``player] "A seesaw must never close the way."),
    .limit "The end of the sweeper is fast enough to knock a player down" (.derived [``sweeper,``player] "A device that nobody fears is decoration.")],[]⟩,
  ⟨3,"Feels light and clumsy, but in control.",[
    .limit "The jump lasts long enough for the ditch" (.derived [``player] "The ditch must be possible.")],[]⟩,
  ⟨4,"Wants to try again for a faster run.",[
    .limit "A run without a hit takes less than twenty seconds" fit],[]⟩,
  ⟨5,"Gets a fair second try.",[
    .limit "Eight new players cross the warm-up yard without a fall or a hit" (.derived [``warmYard] "A lesson must cost nothing."),
    .limit "Nothing reaches a player who waits at a checkpoint" (.derived [``marks] "A hit at the return is not the fault of the player.")],[]⟩,
  ⟨6,"Laughs about the falls of others and of the own player.",[
    .limit "In eight races most players finish in a minute, and the turning logs cause more than half of the falls" fit],[]⟩,
  ⟨7,"Always knows a next wish and gets a rest after each peak.",[],[]⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 7) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``best,``bots,``novices,``crowd,``measures])
  guardBriefMap rows (Brief.MapTopic.blockout ++ Brief.MapTopic.direction) [("Flow of play",[7]),("Solids",[1]),("Moving solids",[2]),("Player body",[3]),
    ("Complete run",[4]),("Checkpoints",[5]),("Crowd and hard places",[6])]
  -- The aim lists no gap, so this check also requires that the simulation contradicts no time and no strain.
  guardBriefFlow aims 7 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 7)
end GamelibTest.TimberRush

/-!
# Timber Cup | Six rounds with real bodies

In Slime Climb players run up a tower ahead of the slime. In Goal Rush two teams push a ball. In Door Dash they look for the false doors in three walls, and half
of them go on. In Fish Yard two teams of six carry fish from the middle to their boats over
turning rollers. In Sinking Raft the edge plates disappear while a beam turns above the raft. The
last round is a race on the course of Timber Rush. Before each round the players try a slow and small copy of its
main device in a lobby. Every lobby has ground below, so a mistake costs only time.

Lengths are meters. Players can grab each other. A grab takes the fish of an opponent.
-/
namespace GamelibTest.TimberCup
open GamelibTest.TimberRush (along left turning seesaw loose player marks fit)
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)

def up : Vec := ⟨0,0,1⟩
/-- Rounds without a finish use only the level of a trail. -/
def arena (level : Blockout) : Trail := {level, start := {}, finish := ⟨⟨0,0,-50⟩,⟨1,1,1⟩⟩}

/-- Six rounds. A lobby comes before each of them and removes nobody. -/
def cup : List Knockout.Round := [⟨"Slime Climb",fun n => (2*n+2)/3,.keep⟩,⟨"Door Dash",fun n => n/2,.order⟩,⟨"Goal Rush",fun n => n/2,.keep⟩,⟨"Fish Yard",fun n => n/2,.keep⟩,⟨"Sinking Raft",fun n => (n+1)/2,.keep⟩,⟨"Timber Rush",fun _ => 1,.order⟩]

/-! ## Fish Yard -/

def roller (name : String) (x rate : Float) : Solid :=
  {name, shape := .cylinder 1 8, at_ := ⟨x,0,-0.6⟩, turns := [(along,90)], drive := .spin left rate}
/-- Each roller carries players toward the fish. Players can run around it. -/
def yard : Blockout := {solids := #[box "yard" ⟨0,0,-0.5⟩ ⟨36,16,1⟩,roller "west roller" (-9) 120,roller "east roller" 9 (-120)]}
def nest (x : Float) : Zone := ⟨⟨x,0,1⟩,⟨4,16,3⟩⟩
def haul (n : Nat) : Rules := .haul ⟨⟨0,0,1⟩,⟨3,16,3⟩⟩ #[nest (-16),nest 16] 30 ((Array.range n).map (·%2))
def crew (n : Nat) : List Bot := (List.range n).map fun i => {
  start := ⟨if i%2 = 0 then -16 else 16,-6 + 2*(i/2).toFloat,0⟩, skill := 60+4*(i/2), grip := 25}
def fish (seed : Nat) : Race := (arena yard).play (haul 12) (crew 12) 40 seed
def totals (rounds : List Race) : List Nat := rounds.foldl (fun s r => List.zipWith (·+·) s r.nests) [0,0]

/-! ## Sinking Raft -/

/-- Rings of plates around the middle plate: zero at the edge. -/
def ring (x y : Nat) : Nat := min (min x (4-x)) (min y (4-y))
def plate (edge inner : Float) (k : Nat) : Solid :=
  let (x,y) := (k%5,k/5)
  let late := 2*(k%4).toFloat
  {box s!"plate {x} {y}" ⟨4*x.toFloat-8,4*y.toFloat-8,-0.3⟩ ⟨3.9,3.9,0.6⟩ with
    gone := match ring x y with | 0 => some (edge+late) | 1 => some (inner+late) | _ => none}
/-- The beam stands still for `wait` seconds, so everybody sees it before it turns. -/
def beam (wait rate : Float) : Solid := {
  name := "beam", shape := .capsule 0.35 20, at_ := ⟨0,0,0.6⟩, turns := [(along,90)], drive := .spin up rate, wait}
def raft (edge inner wait : Float) (rate : Float := 110) : Blockout := {solids := (beam wait rate :: (List.range 25).map (plate edge inner)).toArray}
def circle (n : Nat) : List Bot := (List.range n).map fun i =>
  let a := radians (15 + 360*i.toFloat/n.toFloat)
  {start := ⟨5*a.cos,5*a.sin,0⟩, skill := 60+3*i, grip := 10}
def sink (wait : Float := 4) (seed : Nat := 1) (time : Float := 60) (n : Nat := 6) (rate : Float := 110) : Race :=
  (arena (raft 8 20 wait rate)).play (.survive {} (n/2)) (circle n) time seed
def firstOut (r : Race) : Option Float := r.out.head?.map (·.2)

/-! ## Door Dash -/

/-- Each wall has four doors, and one of them is real. A false door breaks at the first touch. The
belt behind the second wall runs against the players. -/
def doors (x : Float) (real : Nat) : List Solid := (List.range 4).map fun k =>
  {box s!"door {x} {k}" ⟨x,4*k.toFloat-6,1.5⟩ ⟨0.4,4,3⟩ with breaks := if k == real then none else some 0}
def dash (belt : Float := 3) : Blockout where
  solids := (box "track" ⟨30,0,-0.5⟩ ⟨72,16,1⟩ :: doors 14 1 ++ doors 28 2 ++ doors 48 0 ++
    [{box "belt" ⟨38,0,0.05⟩ ⟨10,16,0.1⟩ with belt := ⟨-belt,0,0⟩}]).toArray
def dashTrail (belt : Float := 3) : Trail :=
  {level := dash belt, start := {}, marks := [⟨16,0,0⟩,⟨30,0,0⟩,⟨50,0,0⟩], near := 8, finish := ⟨⟨62,0,1⟩,⟨6,16,3⟩⟩}
def pack (n : Nat) : List Bot := (List.range n).map fun i =>
  {start := ⟨-3 - 1.5*(i/6).toFloat,2.4*(i%6).toFloat-6,0⟩, skill := 50+4*i, lane := 6 - 2.4*(i%6).toFloat}
def doorRace (belt : Float) : Race := (dashTrail belt).race (pack 12) 40
def slowest (r : Race) : Float := r.finished.foldl (fun m x => max m x.2) 0
/-- Shut all doors of the first wall. -/
def shut : Trail := {(dashTrail) with level := {(dash) with solids := (dash).solids.map fun s =>
  if s.at_.x == 14 then {s with breaks := none} else s}}

/-! ## Slime Climb -/

/-- Ramps lead up between two walls. Bars push players down. The slime starts after three seconds. -/
def ramps : Shape := .box ⟨16.6,8,1⟩
def slimeTower (rise : Float) : Blockout where
  floor := -3
  rise := rise
  calm := 3
  solids := ((List.range 6).flatMap fun k : Nat =>
    let x := 20*k.toFloat; let z := 4*k.toFloat
    ([box s!"stage {k}" ⟨x,0,z-0.5⟩ ⟨6,8,1⟩,
      {name := s!"ramp {k}", shape := ramps, at_ := ⟨x+10,0,z+1.5⟩, turns := [(left,-15.95)]},
      {name := s!"bar {k}", shape := .capsule 0.3 7, at_ := ⟨x,0,z+0.7⟩, turns := [(along,90)], drive := .spin up (70 + 10*k.toFloat)}] : List Solid)).toArray
    ++ #[box "top" ⟨122,0,23.5⟩ ⟨10,8,1⟩]
def slimeTrail (rise : Float) : Trail :=
  {level := slimeTower rise, start := ⟨-2.5,0,0⟩, marks := (List.range' 1 5).map fun k => ⟨20*k.toFloat-3,0,4*k.toFloat⟩,
    near := 3, finish := ⟨⟨122,0,25⟩,⟨8,8,3⟩⟩}
def climbers : List Bot := (List.range 8).map fun i => {start := ⟨-2.6,0.9*i.toFloat-3.2,0⟩, skill := 50+5*i, lane := 3 - 0.8*i.toFloat}
/-- Four rounds with a slime of this speed. One round depends too much on chance. -/
def climbs (rise : Float) : List Race :=
  ((List.range' 1 4).map fun seed => Task.spawn fun _ => (slimeTrail rise).race climbers 70 seed).map Task.get

/-! ## Goal Rush -/

def goalNet (x : Float) (width : Float := 26) : Zone := ⟨⟨x,0,1.5⟩,⟨3,width,5⟩⟩
def stadium (mass : Float) : Blockout := {solids := #[box "grass" ⟨0,0,-0.5⟩ ⟨44,26,1⟩,box "north rail" ⟨0,13,1.5⟩ ⟨44,0.5,4⟩,
  box "south rail" ⟨0,-13,1.5⟩ ⟨44,0.5,4⟩,box "west rail" ⟨-22,0,1.5⟩ ⟨0.5,26,4⟩,box "east rail" ⟨22,0,1.5⟩ ⟨0.5,26,4⟩,
  {name := "ball", shape := .ball 1.4, at_ := ⟨0,0,1.4⟩, drive := .free mass 1000}]}
def soccer (teams : Nat → Nat) (n : Nat) (seed : Nat := 1) (mass : Float := 40) : Race :=
  (arena (stadium mass)).play (.goals "ball" #[goalNet (-19.5),goalNet 19.5] ((Array.range n).map teams))
    ((List.range n).map fun i => {start := ⟨if teams i = 0 then -10 else 10,2.2*i.toFloat-7,0⟩, skill := 0, aim := 14}) 60 seed
def soccerTotals : List Nat :=
  let rounds := (List.range' 1 18).map fun seed => Task.spawn fun _ => (soccer (·%2) 6 seed).nests
  rounds.foldl (fun s r => List.zipWith (·+·) s r.get) [0,0]

def yards : List Race := (List.range' 1 3).map fish

/-! ## Lobbies -/

/-- One ramp without a bar. The slime waits for six seconds and then rises slowly. -/
def slimeLobby : Trail where
  level := {floor := -3, rise := 0.3, calm := 6, solids := #[box "lobby ground" ⟨10,0,-1.5⟩ ⟨40,20,1⟩,
    box "lobby stage" ⟨0,0,-0.5⟩ ⟨6,8,1⟩, {name := "lobby ramp", shape := ramps, at_ := ⟨10,0,1.5⟩, turns := [(left,-15.95)]},
    box "lobby top" ⟨21,0,3.5⟩ ⟨8,8,1⟩]}
  start := ⟨-2,0,0⟩
  finish := ⟨⟨22,0,5⟩,⟨5,8,3⟩⟩
/-- One wall with three false doors, without a belt and without rivals. -/
def doorLobby : Trail where
  level := {solids := (box "lobby track" ⟨9,0,-0.5⟩ ⟨30,16,1⟩ :: doors 8 1).toArray}
  start := {}
  finish := ⟨⟨18,0,1⟩,⟨6,16,3⟩⟩
/-- One player pushes a light ball into an open goal. Rails keep the ball on the grass. -/
def ballLobby : Blockout := {solids := #[box "lobby grass" ⟨0,0,-0.5⟩ ⟨24,12,1⟩,box "lobby north" ⟨0,6,1⟩ ⟨24,0.5,3⟩,
  box "lobby south" ⟨0,-6,1⟩ ⟨24,0.5,3⟩,box "lobby west" ⟨-12,0,1⟩ ⟨0.5,12,3⟩,box "lobby east" ⟨12,0,1⟩ ⟨0.5,12,3⟩,
  {name := "ball", shape := .ball 1, at_ := ⟨0,0,1⟩, drive := .free 20 1000}]}
def ballTry (time : Float) : Race :=
  (arena ballLobby).play (.goals "ball" #[goalNet (-10) 12,goalNet 10 12] #[0]) [{start := ⟨-5,1,0⟩, skill := 0, aim := 5}] time
/-- Four fish, one boat and a slow roller. -/
def fishLobby : Blockout := {solids := #[box "lobby yard" ⟨-6,0,-0.5⟩ ⟨20,12,1⟩,roller "slow roller" (-6) 40]}
def fishTry (time : Float) : Race :=
  (arena fishLobby).play (.haul ⟨⟨0,0,1⟩,⟨3,12,3⟩⟩ #[⟨⟨-13,0,1⟩,⟨4,12,3⟩⟩] 4 #[0]) [{start := ⟨-13,0,0⟩, skill := 60}] time
/-- Nine plates lie one meter above the ground. Three of them disappear, and a slow beam turns above them. A badge lies on the
middle plate. -/
def raftLobby : Blockout := {solids := #[box "lobby pool" ⟨0,0,-2⟩ ⟨24,24,1⟩,
  {name := "slow beam", shape := .capsule 0.25 8, at_ := ⟨0,0,0.45⟩, turns := [(along,90)], drive := .spin up 30, wait := 3},
  {name := "badge", shape := .ball 0.3, at_ := ⟨0,0,1⟩, kind := .item}] ++
  ((List.range 9).map fun k => {box s!"lobby plate {k}" ⟨4*(k%3).toFloat-4,4*(k/3).toFloat-4,-0.3⟩ ⟨3.9,3.9,0.6⟩ with
    gone := if k == 0 || k == 5 || k == 7 then some (5+k.toFloat/2) else none}).toArray}
def raftTry : Race := (arena raftLobby).play (.survive {} 1) [{start := ⟨3,3,0⟩, skill := 60},{start := ⟨-3,3,0⟩, skill := 80}] 12
/-- The first of the tested times, in seconds, at which the own team has a point. -/
def firstPoint (round : Float → Race) : Option Float :=
  ((List.range' 2 24).map Nat.toFloat).find? fun t => 0 < ((round t).nests[0]?).getD 0

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Slime lobby", seconds := 10, role := .teach, skill := "climb ahead of slime", strain := 2,
    story := "The mill has stood still since the slime came. A sign promises the cup to the player who wakes it.",
    art := ["slow slime","ramp","sign"]},
  {name := "Slime Climb", seconds := 30, role := .test, skill := "climb ahead of slime", strain := 5, reward := "a place in round two",
    art := ["slime","tower","bubbling"]},
  {name := "Break one", seconds := 20, role := .rest,
    art := ["player list","short tune"]},
  {name := "Door lobby", seconds := 10, role := .teach, skill := "read a false door", strain := 1,
    art := ["one wall of doors"]},
  {name := "Door Dash", seconds := 20, role := .test, skill := "read a false door", strain := 4, reward := "a place in round three",
    art := ["doors","crash sound"]},
  {name := "Break two", seconds := 20, role := .rest,
    art := ["player list"]},
  {name := "Ball lobby", seconds := 15, role := .teach, skill := "push a ball", strain := 1, reward := "the first goal",
    art := ["small ball","open goal"]},
  {name := "Goal Rush", seconds := 60, role := .test, skill := "push a ball", strain := 5, reward := "a place in round four",
    art := ["ball","goals","whistle"]},
  {name := "Break three", seconds := 20, role := .rest,
    art := ["team colors"]},
  {name := "Fish lobby", seconds := 15, role := .teach, skill := "carry and grab", strain := 1, reward := "the first fish in the boat",
    art := ["four fish","small boat"]},
  {name := "Fish Yard", seconds := 40, role := .test, skill := "carry and grab", strain := 6, reward := "a place on the raft",
    art := ["fish","boats","rollers"]},
  {name := "Break four", seconds := 20, role := .rest,
    art := ["finalists"]},
  {name := "Raft lobby", seconds := 12, role := .teach, skill := "keep a place", strain := 2, reward := "a badge",
    art := ["low plates","slow beam","badge"]},
  {name := "Sinking Raft", seconds := 50, role := .test, skill := "keep a place", strain := 8, reward := "a place in the final",
    art := ["plates that shake","beam","splash"]},
  {name := "Break five", seconds := 20, role := .rest,
    art := ["drum roll"]},
  {name := "Log yard", seconds := 20, role := .teach, skill := "balance on a log", strain := 3, reward := "a start number",
    art := ["slow logs","start numbers"]},
  {name := "Timber Rush", seconds := 60, role := .test, skill := "balance on a log", strain := 9, reward := "the cup",
    art := ["logs","cup","victory tune","mill wheel"]}]}

/-- Races and the times of the other rounds. A round with a fixed length has this length as its best time. -/
def measures : List Flow.Measure := [slimeLobby.measure "Slime lobby" {} [40,60,80] 20,(slimeTrail 1.25).measure "Slime Climb",
  doorLobby.measure "Door lobby" {} [40,60,80] 20,(dashTrail).measure "Door Dash",
  {beat := "Ball lobby", best := firstPoint ballTry},{beat := "Goal Rush", best := some 60},
  {beat := "Fish lobby", best := firstPoint fishTry},{beat := "Fish Yard", best := some 40},
  {beat := "Raft lobby", best := if raftTry.out == [] then some 12 else none},
  {beat := "Sinking Raft", best := (sink).out.getLast?.map (·.2)},
  TimberRush.warmUp.measure "Log yard" {} [40,60,80] 50,TimberRush.course.measure "Timber Rush" {} [40,60,80] 130]

def brief : List (Brief Nat) := [
  ⟨1,"Rounds",[``cup],[
    .sample "Seventy-two players leave one winner" (Knockout.issues cup 72 == [] && Knockout.counts cup 72 == [72,48,24,12,6,3,1])]⟩,
  ⟨2,"Level solids",[``yard,``raft,``slimeLobby,``doorLobby,``ballLobby,``fishLobby,``raftLobby],[
    .sample "All solids are valid" (yard.issues == [] && (dash).issues == [] &&
      (slimeTower 1.25).issues == [] && (stadium 40).issues == [] && (raft 8 20 4).issues == []),
    .sample "The solids of the lobbies are valid"
      ([slimeLobby.level,doorLobby.level,ballLobby,fishLobby,raftLobby].all (·.issues == [])),
    .sample "Eight new players leave the slime lobby and the door lobby without a fall"
      (let a := slimeLobby.race climbers 20; let b := doorLobby.race (pack 8) 20
        a.finished.length == 8 && b.finished.length == 8 && a.falls == [] && b.falls == []),
    .sample "In the raft lobby nobody falls, and both players reach the badge"
      (let r := raftTry; r.falls == [] && r.out == [] && r.places.length == 2 && r.places.all fun p => p.flat.length < 1.2)]⟩,
  ⟨3,"Moving solids",[``roller,``beam,``plate],[
    .sample "The end of the beam knocks players down" (match beam 4 110 with
      | {shape := .capsule _ length, drive := .spin _ rate, ..} => (yard.runner).sturdy < radians rate * length/2
      | _ => false),
    .review "Show each plate shaking for two seconds before it disappears."]⟩,
  ⟨4,"Fish Yard",[``haul,``yards],[
    .sample "Over three rounds both boats get nearly the same number of fish"
      (match totals yards with | [a,b] => 4*max a b < 5*min a b | _ => false),
    .sample "Grabs happen in each round and leave no fish without an owner"
      (yards.all fun r => 0 < r.grabs && r.nests.sum + r.pile == 30)]⟩,
  ⟨5,"Sinking Raft",[``sink],[
    .sample "Nobody leaves before the first plates disappear" ((firstOut (sink)).all (8 ≤ ·)),
    .sample "Three players stay, or fewer if players fall together" (let r := sink; 0 < r.left.length && r.left.length ≤ 3),
    .sample "A beam that turns at once removes somebody in four seconds" ((firstOut (sink 0 1 5 12)).any (· < 4)),
    .sample "A beam at 180 degrees per second ends the round in ten seconds" ((sink 4 1 10 6 180).out.length == 3),
    .review "Test the raft with people. The bots gather in the middle and do not wait at the edge."]⟩,
  ⟨6,"Door Dash",[``dash,``pack,``doorRace],[
    .sample "All twelve test players finish in twenty seconds"
      (let r := doorRace 3; r.finished.length == 12 && slowest r < 20),
    .sample "A faster belt slows the players" (slowest (doorRace 0) < slowest (doorRace 5.5)),
    .sample "Nobody passes a wall without a false door"
      (let r := shut.race (pack 12) 15; r.finished == [] && r.places.all (·.x < 14)),
    .review "Test whether players see a difference between real and false doors. They must look the same."]⟩,
  ⟨7,"Slime Climb",[``slimeTower,``climbs],[
    .sample "The slime catches some of eight players and not all"
      ((climbs 1.25).all fun r => 4 ≤ r.finished.length && 0 < r.out.length),
    .sample "Slow slime catches nobody and fast slime catches everybody"
      ((climbs 0.6).all (·.out == []) && (climbs 1.5).all (·.finished == [])),
    .review "Show the height of the slime on the screen."]⟩,
  ⟨8,"Goal Rush",[``stadium,``soccer,``soccerTotals],[
    .sample "Eighteen rounds show no clear advantage of a team"
      (match soccerTotals with | [a,b] => 36 ≤ a+b && (max a b - min a b)^2 ≤ 4*(a+b) | _ => false),
    .review "Test the ball with people. All bots run to the ball and nobody guards a goal."]⟩,
  ⟨9,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (yard,dash,slimeTower 1.25,stadium 40,raft 8 20 4,
  [slimeLobby.level,doorLobby.level,ballLobby,fishLobby,raftLobby],TimberRush.course,TimberRush.warmUp)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Hopes to stay in and never waits long.",[
    .limit "Seventy-two players leave one winner" (.derived [``cup] "A match has one winner.")],[]⟩,
  ⟨2,"Tries each danger once without a loss and then sees it at full size.",[
    .limit "Eight new players leave the slime lobby and the door lobby without a fall" (.derived [``slimeLobby,``doorLobby] "A lesson must cost nothing."),
    .limit "In the raft lobby nobody falls, and both players reach the badge" (.derived [``raftLobby] "A lesson must cost nothing.")],
    ["One lobby holds eight players at most. The screen that sends players to a lobby is not designed yet."]⟩,
  ⟨3,"Sees a danger one moment before it comes.",[
    .limit "The end of the beam knocks players down" (.derived [``beam] "A beam that nobody fears is decoration.")],[]⟩,
  ⟨4,"Helps the team and steals from the other one.",[
    .limit "Over three rounds both boats get nearly the same number of fish" fit],[]⟩,
  ⟨5,"Watches the floor and the others at once.",[
    .limit "Three players stay, or fewer if players fall together" (.derived [``cup] "The next round has three places."),
    .limit "A beam that turns at once removes somebody in four seconds" fit,
    .limit "A beam at 180 degrees per second ends the round in ten seconds" fit],[]⟩,
  ⟨6,"Follows others through a door and feels clever.",[
    .limit "Nobody passes a wall without a false door" (.derived [``dash] "The false door must be the only way."),
    .limit "All twelve test players finish in twenty seconds" fit],[]⟩,
  ⟨7,"Feels the slime close behind.",[
    .limit "The slime catches some of eight players and not all" fit,
    .limit "Slow slime catches nobody and fast slime catches everybody" fit],[]⟩,
  ⟨8,"Pushes the ball together with strangers.",[
    .limit "Eighteen rounds show no clear advantage of a team" fit],[]⟩,
  ⟨9,"Always knows a next wish and gets a rest after each peak.",[],[]⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 9) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``fish,``soccerTotals,``climbs,``raftTry,``firstPoint,``yards,``measures])
  guardBriefMap rows (Brief.MapTopic.arenas ++ Brief.MapTopic.direction) [("Flow of play",[9]),("Rounds",[1]),("Solids",[2]),("Moving solids",[3,6,7]),
    ("Team round",[4,8]),("Survival round",[5])]
  -- The aim lists no gap, so this check also requires that the simulation contradicts no time and no strain.
  guardBriefFlow aims 9 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 9)
end GamelibTest.TimberCup
