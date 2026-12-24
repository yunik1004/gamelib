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

def along : Vec := ⟨1,0,0⟩
def left : Vec := ⟨0,1,0⟩
def up : Vec := ⟨0,0,1⟩
def box (name : String) (at_ size : Vec) : Solid := {name, shape := .box size, at_}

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
def best (c : Trail) (steps : Nat := 0) : Option Float :=
  match (c.run? {width := 8} steps).script? with
  | some s => if c.confirms s steps then some (seconds c.level s) else none
  | none => none
def bots (n : Nat) : List Bot := (List.range n).map fun i => {
  start := ⟨-8 + (i/8).toFloat*1.2,-5 + (i%8).toFloat*1.4,0⟩, delay := 10+i%7, skill := 60+2*i
  aim := (i%12).toFloat, lane := -1.5 + (i%4).toFloat}
/-- Players with a low skill for the yard. -/
def novices : List Bot := (List.range 8).map fun i => {
  start := ⟨-3,1.4*i.toFloat-5,0⟩, skill := 40+5*i, lane := -1.5+(i%4).toFloat}
def crowd (seed : Nat := 1) : Race := course.race (bots 20) 60 seed
/-- Falls between two distances from the start line. -/
def fallsIn (r : Race) (a b : Float) : Nat := (r.falls.filter fun p => a ≤ p.x && p.x < b).length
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
def part (c : Trail) (src dst : Nat) (beat : String) : Flow.Measure := (c.between src dst).measure beat {} [40,60,80] 20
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
    .sample "Most players finish in a minute, and the turning logs cause the most falls"
      (let r := crowd; 15 ≤ r.finished.length && r.falls.length < 2 * fallsIn r (-9) 11),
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
    .limit "Most players finish in a minute, and the turning logs cause the most falls" fit],[]⟩,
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
