import Gamelib.Interaction.Menu
import Gamelib.Presentation.Feedback.Animation
import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.Racing
import Gamelib.Time.TimeTrial
import Gamelib.Time.Voices
import Gamelib.Verification.Balance.Audit

/-!
# Dynamo Post | Eight mail karts race through a harbor town at night

Each evening the post of a harbor town goes to the fastest driver. Eight electric karts race two or three laps. A slide through a corner turns the dynamo of the kart,
and the lamp on the roof shows its charge. At the end of the slide the charge becomes speed. Parcels on the road hold tools, and the last drivers get the strongest ones.

Lengths are meters, times are seconds and angles are degrees. The karts of the simulation have a direction and a speed. They have no wheels and no suspension.
The drivers follow simple rules and make random mistakes. So the rates compare versions of the design, and they do not predict real players.
-/
namespace GamelibTest.DynamoPost
open Gamelib Gamelib.DesignDoc Racing Vehicle Road
open Blockout (Vec Solid)

/-! ## Karts and the slide. The four karts share the times of the charges. -/

/-- Seconds of a slide and the seconds of the boost after it. The lamp shows amber, sky and ember. -/
def charges : List (Float × Float) := [(1,0.2),(1.8,0.55),(2.8,1.1)]
/-- `slide` is the grip in a slide, and in a slide each kart turns up to 40 percent faster. -/
def kart (name : String) (top pull grip slide : Float) (agile mass : Float) : Vehicle := {name, top, pull, grip, mass, agile, slide := some {grip := slide, agile := 1.4*agile, levels := charges}}
def sorter : Vehicle := kart "Sorter" 22 15 15 25 126 150
def express : Vehicle := kart "Express" 22.2 12 14.6 24.6 120 170
def sparrow : Vehicle := kart "Sparrow" 21.9 18 15.6 25.4 135 120
def boiler : Vehicle := kart "Boiler" 22.1 12 14.6 25 118 260
def karts : List Vehicle := [sorter,express,sparrow,boiler]

/-! ## Courses -/

/-- A closed road and its shortcuts. A part that does not close gives an empty course, and the first row of the brief fails. -/
def course (name : String) (l : List Piece) (i j : Nat) (swaps : List Swap := []) (boxes pads : List Float := []) (laps : Nat := 3) : Course :=
  match (({pieces := l} : Road).close? i j).elim (.error name) fun r => Course.of? name r swaps boxes pads laps with | .ok c => c | .error _ => {(default : Course) with name}
def tagged (tag : String) (length : Float) (width : Float := 8) : Piece := {Road.go length width with tag}
def quayRoad : List Piece := [go 120 15,arc 30 90 15,go 40 14,arc 22 90 14,go 60 12,arc 22 (-60) 12,arc 26 120 12,go 50 12,arc 26 120 14,go 20 15]
def quay : Course := course "Quay Ring" quayRoad 0 7 [⟨4,4,[go 4 9,tagged "sand" 44,go 12 8,arc 30 60 9,go 20 11],(2,4)⟩] [160,330,480] [30]
def dunes : Course := course "Kite Dunes" [go 70 14,arc 45 150 14 4,go 45 13 2,arc 30 (-90) 13,go 40 13 (-3),arc 40 180 14 (-3),go 60 14,arc 34 (-60) 13,go 30 12,arc 38 180 14] 0 6
  [⟨2,3,[go 4 10,arc 45 (-30) 10,go 4 9,tagged "gap" 19 9,go 8 9,arc 26 (-60) 10,go 20 11 (-1)],(0,6)⟩] [40,260,480,640] [215] 2
def foundry : Course := course "Foundry Eight" [go 40 14,arc 34 240 13 7,go 70 12,go 70 12,arc 34 (-240) 13 (-7),go 100 14] 0 3 [] [100,260,420]
def attic : Course := course "Attic Alley" [go 60 13,arc 15 180 12,go 60 10,arc 15 (-180) 12,go 35 10,arc 14 180 12,go 82 11,arc 16 90 11,go 40 11,arc 16 90 12,go 20 13] 0 8 [] [30,160,330]
def courses : List Course := [quay,dunes,foundry,attic]

/-! ## Tools, crane and help. The weights are percent for each place, the leader first. -/

/-- `cell` is a boost, `tacks` is a trap behind the kart, `gull` flies to the next kart ahead, `bell` stops one attack, `whistle` slows down everybody ahead, and `express` is a long boost that nothing stops. -/
def items : List Item := [
  ⟨"cell",.boost 1.9,[10,25,35,40,45,45,45,40]⟩,
  ⟨"tacks",.trap,[45,25,15,10,5,0,0,0]⟩,
  ⟨"gull",.shot 42 1.5 110,[0,15,30,35,35,30,20,10]⟩,
  ⟨"bell",.shield,[45,35,20,15,10,5,0,0]⟩,
  ⟨"whistle",.slow 1.6 0.72,[0,0,0,0,5,10,15,20]⟩,
  ⟨"express",.sure 3.5,[0,0,0,0,0,10,20,30]⟩]
/-- The crane puts a fallen kart behind the gap. A place before the gap is wrong: a weak driver falls again and again there. -/
def world : World := {gravity := 18, crane := 2.6, over := true}
def rules : Rules := {world, items, help := 0.15}

/-! ## Many races -/

/-- The four drivers of the library fit to this game. Their numbers are guesses. -/
def drivers : List Driver := Driver.ladder

def ace : Driver := drivers.getLastD default
def seats (v : Nat → Vehicle) (d : Nat → Driver) (lurk : Float := 0) : Array Seat := (Array.range 8).map fun i => {id := i, vehicle := v i, driver := d i, lurk := if i == 0 then lurk else 0}
/-- Two drivers of each kind in the same kart. -/
def club : Array Seat := seats (fun _ => sorter) fun i => drivers[i%4]?.getD default
/-- Equal drivers, two in each kart. -/
def garage : Array Seat := seats (fun i => karts[i%4]?.getD default) fun _ => .regular
/-- Eight equal drivers. The first one stays 60 meters behind the leader on purpose. -/
def crowd : Array Seat := seats (fun _ => sorter) (fun _ => .regular) 60
/-- The mean time of four laps with different mistakes. -/
def lap (c : Course) (k : Vehicle) (d : Driver) (g : World := world) : Float := ((List.range 4).map fun s => (k.lapTime g d c.main c.best s).getD 999).sum/4

/-! ## Houses and rails -/

/-- Houses that a driver cannot look through. -/
def houses (c : Course) : List Solid := match c.name with
  | "Quay Ring" => [.box "ice house" ⟨75,58,6⟩ ⟨50,34,12⟩,.box "crane" ⟨10,60,9⟩ ⟨6,6,18⟩]
  | "Kite Dunes" => [.box "lighthouse" ⟨170,52,11⟩ ⟨9,9,22⟩,.box "boat shed" ⟨60,38,3⟩ ⟨40,14,6⟩]
  | "Foundry Eight" => [.box "north furnace" ⟨35,38,8⟩ ⟨22,22,16⟩,.box "south furnace" ⟨-85,-38,8⟩ ⟨22,22,16⟩]
  | _ => [.box "sorting shelf" ⟨60,15,3⟩ ⟨60,8,6⟩,.box "letter wall" ⟨30,45,3⟩ ⟨40,6,6⟩]
def level (c : Course) : Blockout := c.level (houses c)
/-- The search looks on both sides of the road after each 12 meters. With one open tile of five meters it found 38 of 40 holes on four courses. -/
def leaks (c : Course) (gaps : List Nat := []) : List (Float × Float) := c.leaks (houses c) {build with gaps}

/-! ## Camera -/

/-- The view opens at a boost from `tall` by `opens` degrees in half a second. -/
def camera : Viewpoint.Chase := {back := 5.5, up := 2.8, ahead := 10, rise := 1, tall := 50, lag := 0.25}
def opens : Float := 8
/-- The greatest speed: a kart far behind the leader with a boost. -/
def fastest (l : List Vehicle) (g : Rules) : Float := l.foldl (fun m k => max m (k.top*(1+g.help)+k.extra)) 0
/-- With less motion the view never opens, and the camera turns later. -/
def quiet : Viewpoint.Chase := {camera with lag := 0.7}
def boostSpeed : Float := 27.5
/-- The camera behind an ace on a course, in 20 looks per second. -/
def ridden (c : Course) (cam : Viewpoint.Chase) : List (Float × Viewpoint) :=
  let run := sorter.drive world .ace c.main (sorter.guide world c.main c.best) c.main.length
  cam.along (run.toList.map fun r => (r.time,c.main.point r.s r.d,(c.main.at_ r.s).heading+Road.degrees r.turn))

/-! ## Checkpoints and points -/

/-- A gate stands after each part of a lap, but not on a part that a shortcut leaves out. -/
def gates (c : Course) (parts : Nat := 8) : List Float := ((List.range (parts-1)).map fun i => (i+1).toFloat*c.main.length/parts.toFloat).filter fun g => c.ways.all fun w => g < w.fork || w.join+w.saves < g
/-- The gates of a run in hundredths of a second. `skip` leaves out one gate, as a kart does that finds a hole in the rail. -/
def record (c : Course) (d : Driver) (parts : Nat := 8) (skip : Option Nat := none) : List (TimeTrial.Crossing Nat) :=
  let run := sorter.drive world d c.main (sorter.guide world c.main c.best d.share) (2*c.main.length+1)
  let marks := (List.range 2).flatMap fun n => ((gates c parts).zipIdx.filterMap fun (g,i) => if skip == some i then none else some (n.toFloat*c.main.length+g,TimeTrial.Mark.gate i)) ++ [((n+1).toFloat*c.main.length,.finish)]
  let times := marks.map fun (s,e) => (((passed run s).getD 0*100).round.toUInt64.toNat,e)
  (times.zip (0 :: times.map (·.1))).map fun ((t,e),before) => ⟨t-before,e⟩
def cup : PointMatch := {places := [12,9,7,5,4,3,2,1], rounds := 4, countback := true}
/-- Four races in a row are one cup, because the drivers with the same number return. -/
def cups (l : List Record) : List (List PointMatch.Row) :=
  let row (r : Record) : PointMatch.Row := (List.range 8).map fun id => r.heat.places.getD ((r.seats.toList.findIdx (·.id == id))) 7
  (List.range (l.length/4)).map fun k => ((l.drop (4*k)).take 4).map row
/-- The order at the finish: time in milliseconds, then the better place at the start of the last lap, then the number of the seat. -/
def finishOrder (l : List (Nat × Nat × Nat)) : List Nat := (l.mergeSort (preferBy [ascending (·.1),ascending (·.2.1),ascending (·.2.2)])).map (·.2.2)
/-- Seconds for a medal over the laps of a race: the driver of the medal alone on the course, and three percent. -/
def medal (c : Course) (d : Driver) : Float := let goal := c.laps.toFloat*c.main.length; 1.03*(passed (sorter.drive world d c.main (sorter.guide world c.main c.best d.share) goal) goal).getD 999

/-! ## Controls -/

inductive Act where | steer | gas | slide | tool | back | brake deriving Repr, BEq, DecidableEq
def twoHands : Grasp Act := ⟨"two hands",[⟨.steer,"left stick","left thumb"⟩,⟨.gas,"RT","right index"⟩,⟨.slide,"RB","right middle"⟩,⟨.tool,"LB","left index"⟩,⟨.back,"Y","right thumb"⟩,⟨.brake,"LT","left middle"⟩]⟩
/-- The kart gives gas and brakes alone. -/
def oneHand : Grasp Act := ⟨"left hand",[⟨.steer,"left stick","left thumb"⟩,⟨.slide,"LT","left middle"⟩,⟨.tool,"LB","left index"⟩]⟩
def grasps : List (Grasp Act) := [twoHands,oneHand]
/-- Actions that a player does at the same time. -/
def moments : List (List Act) := [[.steer,.gas,.slide],[.steer,.gas,.slide,.tool],[.steer,.gas,.back],[.steer,.brake]]
/-- With help, a novice keeps the line and the kart brakes in time. The help changes the driver and not the kart. -/
def helped : Driver := {Driver.novice with name := "helped novice", share := 0.7, wobble := 0.8, lapse := 4, trust := 0.96, careful := true}

/-! ## Picture. Each player has a view, and the interface scales with it. -/

def tok {A : Type} (name : String) (value : A) (means : String) : Menu.Token A := ⟨name,value,means⟩
def style : Menu.Style where
  colors := [tok "night" ⟨16,18,34⟩ "a plate that carries text",tok "sail" ⟨250,246,232⟩ "text",tok "amber" ⟨255,196,64⟩ "the first charge",tok "sky" ⟨72,150,255⟩ "the second charge",
    tok "ember" ⟨180,20,56⟩ "the full charge",tok "road" ⟨84,88,104⟩ "the road"]
  faces := [tok "place" {size := 96, least := 3} "the place",tok "fact" {size := 40} "lap, time and warnings"]
def look : Menu.Look := style.look
/-- The interface of one view. `scale` is the size of the text. A bell sign and the word name the kind of an attack, so the color carries nothing alone. -/
def hud (name : String) (w h scale : Rat) (warn : Bool) : Menu.Screen :=
  let plate (n : String) (order : Nat) (x y a b : Rat) (face text : String) : Menu.Element :=
    {name := n, order, shape := .box x y a b, fill := .flat "night", labels := [{text, face, ink := "sail", at_ := ⟨x+12*scale,y+6*scale⟩, width := a-24*scale}]}
  let (l,t) := (w/20+4,h/20+4)
  {name, width := w, height := h, back := .flat "road", elements := [
    plate "place" 1 l (h-t-128*scale) (150*scale) (128*scale) "place" "8",
    plate "lap" 2 l t (230*scale) (62*scale) "fact" "Lap 3/3",
    plate "tool" 3 (w-l-230*scale) t (230*scale) (62*scale) "fact" "Express",
    {name := "map", shape := .box (w-l-170*scale) (h-t-170*scale) (170*scale) (170*scale), fill := .flat "night"}] ++
    if warn then [plate "warning" 4 (w/2-150*scale) (h-t-62*scale) (300*scale) (62*scale) "fact" "◀ Gull 2 s"] else []}
def views : List (String × Rat × Rat × Rat) := [("one player",1920,1080,1),("two players",1920,540,3/4),("four players",960,540,3/4)]
/-- The part of the view in which the road lies: the middle half of the width, from a third to three quarters of the height. No plate covers it. -/
def roadFree (s : Menu.Screen) : Bool := (List.range 13).all fun i => (List.range 9).all fun j =>
  s.paint ⟨s.width/4+s.width/2*i/12,s.height/3+s.height*5/12*j/8⟩ == s.back
def tv : Menu.Device := {name := "television", height := 68, distance := 250, arc := 14}

/-! ## Sound and motion, in 60 ticks for each second -/

/-- The worst second: eight engines, two slides, a hit, a gull, a bell and the horn of the last lap. The number is the importance. -/
def sounds : List (Booking Bool Nat) :=
  (List.range 8).map (fun i => ⟨true,if i == 0 then 9 else 1,⟨0,60,by decide⟩⟩) ++ [⟨true,5,⟨5,50,by decide⟩⟩,⟨true,4,⟨10,45,by decide⟩⟩,⟨true,8,⟨12,30,by decide⟩⟩,⟨true,10,⟨14,58,by decide⟩⟩,⟨true,7,⟨20,40,by decide⟩⟩,⟨true,10,⟨0,55,by decide⟩⟩]
def voices : VoicePool Nat := ⟨12,id⟩
/-- The pitch of the engine as a factor. -/
def pitch (v : Float) : Float := 0.7+0.9*v/27.5
/-- Keys of the spin after a hit: angle of the body in degrees. The clip ends when the control returns. -/
def spinClip : Animation Nat Int := ⟨[⟨0,0⟩,⟨12,140⟩,⟨30,300⟩,⟨48,370⟩,⟨60,360⟩]⟩
def hopClip : Animation Nat Int := ⟨[⟨0,0⟩,⟨4,12⟩,⟨10,0⟩]⟩

/-! ## Progress -/

/-- Stamps are the coins. A place gives stamps, and karts and courses cost some. -/
def office : Career.Shop := {items := [⟨"Express",[30],[]⟩,⟨"Sparrow",[45],[]⟩,⟨"Boiler",[60],[]⟩,⟨"Foundry Eight",[40],[]⟩,⟨"Attic Alley",[60],[(3,1)]⟩,⟨"colors",[25,25,25,25,25,25],[]⟩]}
/-- A player who gets better: the mean place goes from the last one to the third one in forty races. -/
def career (seed : Nat) (office : Career.Shop := office) : List (Career.Entry Nat) :=
  Career.play office office.cheapest (fun _ past d => let (n,_) := d.roll 5; let place := min 7 (n+(40-min 40 past.length)/10); (place,10-place)) 80 (.ofSeed seed)
def flow : Flow := {quiet := 60, beats := [
  {name := "Horn of the ferry", seconds := 8, role := .story, strain := 1, story := "The last ferry leaves at midnight, and its mail is still in town.", art := ["ferry horn","eight lamps","rain on the quay"]},
  {name := "First corner", seconds := 9, role := .teach, skill := "steer", strain := 2, reward := "a boost from a lamp plate", art := ["lamp plate","gulls take off"]},
  {name := "First parcel", seconds := 10, role := .teach, skill := "tools", strain := 3, reward := "a tool", art := ["parcel paper","string snaps"]},
  {name := "Long bend", seconds := 9, role := .teach, skill := "slide", strain := 4, reward := "the first charge", art := ["dynamo hum","amber lamp"]},
  {name := "Bent road", seconds := 6, role := .test, skill := "steer", strain := 3, reward := "the view of the start", art := ["wet stones"]},
  {name := "Second lap", seconds := 23, role := .test, skill := "slide", strain := 5, reward := "a place", art := ["sky lamp"]},
  {name := "Last lap", seconds := 28, role := .twist, skill := "tools", strain := 7, reward := "the stamp of the race", art := ["fast drums","express whistle"]},
  {name := "Stamping", seconds := 12, role := .rest, strain := 1, reward := "stamps for the office", story := "The postmaster stamps the winner's letter with a crown.", art := ["stamp thump","order board"]}]}

/-! ## Online: the server looks at the past of the thrower -/

/-- Eight ticks of 30 in a second are 267 milliseconds. -/
def online : LagCompensation := ⟨8,.ordered⟩
/-- Centimeters of a kart at full speed after some ticks. -/
def past (tick : Nat) : Option Nat := some (2200*tick/30)
/-- The player saw the target at the tick `seen` and hits within 120 centimeters. The server gets the throw at the tick 100. -/
def thrown (seen : Nat) (rules : LagCompensation := online) : Option Bool :=
  match rules.receive past (fun place aim : Nat => some (((place : Int)-aim).natAbs ≤ 120 : Bool)) 100 0 ⟨0,seen,2200*seen/30⟩ with | .ok (_,hit) => some hit | .error _ => none

/-! ## Questions about the design. Each one is a function of the whole design, so the same question judges the design and its faulty versions. -/

/-- The parts of the design that the questions read. `club`, `garage` and `crowd` are the seats of the test races, and `first` and `runs` choose the races. -/
structure Game where
  courses : List Course := courses
  karts : List Vehicle := karts
  drivers : List Driver := drivers
  helped : Driver := helped
  rules : Rules := rules
  club : Array Seat := club
  garage : Array Seat := garage
  crowd : Array Seat := crowd
  level : Course → Blockout := level
  /-- Tiles whose rails are open. -/
  open_ : List Nat := []
  /-- A lap has this number of parts with a gate between them, and the lap counter knows all gates or only some. -/
  parts : Nat := 8
  known : Nat → Nat := id
  cup : PointMatch := cup
  camera : Viewpoint.Chase := camera
  quiet : Viewpoint.Chase := quiet
  office : Career.Shop := office
  flow : Flow := flow
  first : Nat := 0
  runs : Nat := 80

def pairs {A : Type} (l : List A) : List (A × A) := l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).map (a,·)
def wins {A : Type} [DecidableEq A] (l : List Record) (label : Seat → A) (a : A) : Rat := (Lab.firsts (table l label) a).1/(l.length : Rat)

namespace Game
variable (g : Game)
def kart : Vehicle := g.karts.headD default
def best : Driver := g.drivers.getLastD default
def played (l : Array Seat) (runs : Nat := g.runs) (r : Rules := g.rules) : List Record := races r g.courses.toArray l runs g.first
/-- The same races with their results, first for the design and then without help at the back. -/
def field : List Record := g.played g.club
def plain : List Record := g.played g.club g.runs {g.rules with help := 0}
def shop : List Record := g.played g.garage (2*g.runs)
def waiting : List Record := g.played g.crowd
def lap (c : Course) (d : Driver) (k : Vehicle := g.kart) : Float := DynamoPost.lap c k d g.rules.world

def closed : Bool := g.courses.all fun c => c.main.road.issues == [] && 450 ≤ c.main.length && c.main.length ≤ 950
def apart : Bool := g.courses.all fun c => c.main.crossings (apart := 10) (margin := build.edge) == [] && c.ways.all (·.lane.crossings (apart := 10) == [])
def wide : Bool := g.courses.all fun c => c.main.road.pieces.all (·.width ≥ 3*1.4+4) && c.ways.all fun w => w.lane.road.pieces.all (·.width ≥ 2*1.4+4)
def holds : Bool := g.courses.all fun c => g.karts.all fun k => c.main.road.hard k (0.8*k.top) true == []
def differ : Bool := (pairs g.courses).all fun (a,b) => 0.6 ≤ a.unlike b
def solid : Bool := g.courses.all fun c => (g.level c).issues == []
def tightRails : Bool := g.courses.all fun c => (leaks c g.open_).isEmpty
def counted : Bool := g.courses.all fun c =>
  let n := (gates c g.parts).length
  let trial : TimeTrial Nat := {gates := List.range (g.known n), laps := 2}
  ((trial.finish {} (record c g.best g.parts)).map (·.laps.length)) == some 2 && (List.range n).all fun i => (trial.finish {} (record c g.best g.parts (some i))).isNone
def fairWays : Bool := g.courses.all fun c => c.ways.all fun w =>
  match c.detour w g.kart g.rules.world .regular,c.detour w g.kart g.rules.world .regular 1.9 with | some (a,b),some (x,y) => a+0.3 ≤ b && y+0.3 ≤ x | _,_ => false
def gated : Bool := g.courses.all fun c => let l := gates c g.parts; 4 ≤ l.length && c.ways.all fun w => l.all fun s => s < w.fork || w.join+w.saves < s
/-- The best kart of a course and the seconds between it and the worst kart. -/
def bestKart (c : Course) : String × Float :=
  let t := g.karts.map fun k => (k.name,g.lap c .regular k)
  let best := t.foldl (fun a b => if b.2 < a.2 then b else a) ("",1e9)
  (best.1,t.foldl (fun m b => max m b.2) 0-best.2)
def manyBest : Bool := let l := g.courses.map g.bestKart; 2 ≤ (l.map (·.1)).eraseDups.length && l.all (·.2 ≤ 1.5)
def slidePays : Bool := (g.courses.filter (·.name != "Kite Dunes")).all fun c => g.lap c g.best+0.5 ≤ g.lap c {g.best with slides := 0}
/-- Slides of 0.5 to 3.75 seconds from side to side on an endless straight. -/
def noSnake : Bool := g.karts.all fun k => (List.range 66).all fun i => k.snake (0.5+i.toFloat*0.05) ≤ 0
/-- Each kart gets a new boost at each tick for three seconds, in the last place with full help. -/
def capped : Bool := let l := ({pieces := [Road.go 900 12]} : Road).lane; g.karts.all fun k =>
  ((List.range 60).foldl (fun r _ => k.step g.rules.world l {r with boost := r.boost+1} {} (1+g.rules.help)) {v := k.top}).v ≤ 32
def linePays : Bool := g.courses.all fun c => g.lap c g.best+1 ≤ g.lap c {g.best with share := 0}
def ladder : Bool := g.courses.all fun c => let t := g.drivers.map fun d => g.lap c d; (t.zip t.tail).all fun (a,b) => b+0.2 ≤ a
def helps : Bool := g.courses.all fun c => g.lap c g.helped+2 ≤ g.lap c (g.drivers.headD default)
/-- The chance of a strong tool never falls toward the back, and no chance changes by more than 20 percent from one place to the next. -/
def oddsRise : Bool :=
  let l := g.rules.items
  let strong (p : Nat) := chance l p "whistle"+chance l p "express"
  (List.range 8).all (fun p => (l.map (·.weights.getD p 0)).sum == 100) && (List.range 7).all fun p => strong p ≤ strong (p+1) && l.all fun i => let d := chance l p i.name-chance l (p+1) i.name; -1/5 ≤ d && d ≤ 1/5
def calmLeader : Bool := ["gull","whistle","express"].all (chance g.rules.items 0 · == 0)
def warnedShots : Bool := g.rules.items.all fun i => match i.effect with | .shot _ warning _ => g.drivers.all fun d => d.react+0.2 ≤ warning | _ => true
def hitPrice : Bool := match hitCost g.rules g.kart,fallCost g.rules g.kart 19 with | some a,some b => 1.5 ≤ a && a ≤ 2.5 && a < b && b ≤ 4 | _,_ => false
/-- Seconds of warning before each corner at the greatest speed for the views of one, two and four players. -/
def warned : Bool := g.courses.all fun c => let scene := Blockout.Scene.blocks (g.level c); [16/9,32/9].all fun aspect => (c.warnings scene {g.camera with aspect} (fastest g.karts g.rules)).all (1 ≤ ·.2)
def clearRoad : Bool := (g.camera.blind 1.5 1).any (· ≤ 8)
def calmCamera : Bool := g.courses.all fun c => (ridden c g.camera).length > 200 && Viewpoint.swing (ridden c g.camera) ≤ 90 && Viewpoint.swing (ridden c g.quiet) ≤ 70
def ownsAll : Bool := (List.range 20).all fun s => let l := career s g.office; (Career.complete? g.office l).any (fun n => 40 ≤ n && n ≤ 70) && Career.drought g.office l ≤ 8
def medals : Bool := g.courses.all fun c => let l := g.drivers.map (medal c); (l.zip l.tail).all fun (a,b) => b < a
def pointsFall : Bool := g.cup.places.Pairwise (· > ·) && finishOrder [(70123,1,4),(70123,0,6),(69999,5,2)] == [2,6,4]
end Game

/-! ## Questions about many races. They read the results, so one set of races answers all of them. -/

def spread (l : List Record) : Float := (median (l.filterMap (·.heat.spread?))).getD 1e9
def fairKarts (l : List Record) : Bool := karts.all fun k => let r := wins l (·.vehicle.name) k.name; 3/20 ≤ r && r ≤ 7/20
def control (l : List Record) : Bool := l.all (·.heat.helpless ≤ 4)
def acesWin (l : List Record) : Bool := let r := wins l (·.driver.name) "ace"; 1/2 ≤ r && r ≤ 9/10
def leaderHolds (l : List Record) : Bool := let r := part l (·.heat.held); 1/2 ≤ r && r ≤ 17/20
def lurkerLoses (l : List Record) : Bool := wins l (·.id) 0 < 1/8
def together (l : List Record) : Bool := spread l ≤ 14
def arrive (l : List Record) : Bool := l.all (·.heat.complete)
/-- The help shortens the race for the last place by a second in the mean of all pairs. Both races of a pair have the same start order and the same seed. -/
def helpWorks (with_ without : List Record) : Bool :=
  let l := (with_.zip without).filterMap fun (a,b) => do return (← b.heat.spread?)-(← a.heat.spread?)
  l.length == with_.length && l.length.toFloat ≤ l.sum
/-- Half of the cups are open before the last race. -/
def openCups (m : PointMatch) (l : List Record) : Bool := let c := cups l; !c.isEmpty && c.length ≤ 2*c.countP fun rows => (m.hopeful 8 (rows.take 3)).length ≥ 2

/-- The first corner, the first parcel and the first slide of a new player, in this order and with a second and a half between them. -/
def lessons (c : Course) : Bool :=
  let l := [c.corners.getD 0 0,c.boxes.headD 0,c.corners.getD 1 0]
  l.headD 0 > 3*17 && (l.zip l.tail).all fun (a,b) => a+1.5*17 ≤ b
/-- Seconds of a drive on the first course for the best driver and for a new one. -/
def measures : List Flow.Measure :=
  let run (d : Driver) := sorter.drive world d quay.main (sorter.guide world quay.main quay.best d.share) (2*quay.main.length)
  let (a,b) := (run .ace,run .novice)
  let row (beat : String) (s t : Float) : Flow.Measure := {beat, best := between a s t, usual := between b s t}
  let n := quay.main.length
  [row "First corner" 0 158,row "First parcel" 158 198,row "Long bend" 198 280,row "Bent road" 280 345,row "Second lap" n (2*n),row "Last lap" n (2*n)]

def game : Game := {}
def field : List Record := game.field

def brief : List (Brief Nat) := [
  ⟨1,"Courses",[``courses],[
    .sample "Each road ends where it begins, and each piece has a length" (game.closed),
    .sample "No two parts of a road touch" (game.apart),
    .sample "Three karts fit side by side on each main road, and two fit on each other way" (game.wide),
    .sample "Each kart holds the middle of each corner with a slide at 80 percent of its top speed" (game.holds),
    .sample "Two courses always differ clearly" (game.differ)]⟩,
  ⟨2,"Solids and rails",[``level,``leaks],[
    .sample "The solids are valid" (game.solid),
    .sample "The search finds no hole in the rails of any course" (game.tightRails)]⟩,
  ⟨3,"Laps and gates",[``gates,``record],[
    .sample "Two laps count with all gates and do not count with a missed gate" (game.counted)]⟩,
  ⟨4,"Shortcuts",[``quay,``dunes],[
    .sample "Each shortcut costs time without a tool and wins time with a cell" (game.fairWays),
    .sample "At least four gates stand on each course, and none lies on a part that a shortcut leaves out" (game.gated)]⟩,
  ⟨5,"Karts",[``karts],[
    .sample "At least two karts are the best on some course, and the worst kart loses at most one and a half seconds in a lap" (game.manyBest),
    .sample "Each kart wins 15 to 35 of 100 races among equal drivers" (fairKarts game.shop),
    .review "Test in the engine whether a player feels the weight of Boiler. The simulation pushes karts only to the side."]⟩,
  ⟨6,"Slide",[``charges,``sorter],[
    .sample "The slide wins half a second in each lap of the three short courses" (game.slidePays),
    .sample "Sliding from side to side on a straight road is never faster" (game.noSnake),
    .sample "Boosts do not add up, and no kart is faster than 32 meters per second" (game.capped),
    .conflict "On Kite Dunes the slide wins only 0.12 seconds in a lap, because its corners are wide. Longer charges change this, but then sliding from side to side on a straight road wins too.",
    .review "Does the slide feel good? Test the hop, the hum and the first charge with players before the courses are built."]⟩,
  ⟨7,"Line",[``Lane.racing],[
    .sample "The best line wins a second in each lap against the middle of the road" (game.linePays)]⟩,
  ⟨8,"Drivers",[``drivers],[
    .sample "Each level of the drivers is at least 0.2 seconds faster in a lap than the level below" (game.ladder),
    .sample "The help for new players saves two seconds in each lap" (game.helps)]⟩,
  ⟨9,"Tools",[``items],[
    .sample "Each place has 100 percent, and the strong tools become more frequent toward the back" (game.oddsRise),
    .sample "The leader gets no attack that flies forward" (game.calmLeader),
    .sample "Each driver has time to answer a gull" (game.warnedShots),
    .sample "A hit costs one and a half to two and a half seconds, and a fall costs at most four" (game.hitPrice),
    .sample "Nobody is without control for more than four seconds" (control field)]⟩,
  ⟨10,"Luck and skill",[``field],[
    .sample "The aces win 50 to 90 of 100 races, and somebody else wins too" (acesWin field),
    .sample "The leader before the last lap wins 50 to 85 of 100 races" (leaderHolds field),
    .sample "A driver who waits at the back for strong tools wins fewer races than the fair share of one in eight" (lurkerLoses game.waiting)]⟩,
  ⟨11,"Catch-up",[``rules,``Game.plain],[
    .sample "In half of the races the last kart arrives at most 14 seconds after the first one" (together field),
    .sample "Every kart arrives" (arrive field),
    .sample "The help at the back shortens this time by a second in the mean of pairs of races with and without help" (helpWorks field game.plain)]⟩,
  ⟨12,"Cup",[``cup],[
    .sample "The points fall with each place, and a tie has an order" (game.pointsFall),
    .sample "Half of the cups are open before the last race" (openCups cup field)]⟩,
  ⟨13,"Online",[``online],[
    .sample "A throw counts as the thrower saw it with a delay of 267 milliseconds, and not with a longer one" (thrown 92 == some true && thrown 91 == none),
    .review "Test with a real network. The model has no prediction of the other karts, and the simulation uses floating-point numbers, and `exp`, `sin`, `cos` and `atan` can differ in the last digits between two systems. So two machines can get two results. One machine must decide, or the engine needs its own exact functions."]⟩,
  ⟨14,"Camera",[``camera,``quiet],[
    .sample "The driver sees each corner at least one second before it at the greatest speed, in the view of one, two and four players" (game.warned),
    .sample "The kart hides less than eight meters of the road" (game.clearRoad),
    .sample "The view opens by at most 20 degrees in a second" (opens/0.5 ≤ 20),
    .sample "The camera turns at most 90 degrees in a second, and with less motion at most 70" (game.calmCamera),
    .review "Test the camera with players who feel sick quickly. No number here says which turn is comfortable."]⟩,
  ⟨15,"Controls",[``grasps],[
    .sample "No finger has two tasks at the same time, with two hands and with one hand" (grasps.all fun g => (g.faults moments).isEmpty && g.missing [.steer,.slide,.tool] == [])]⟩,
  ⟨16,"Interface and split screen",[``hud,``style],[
    .sample "The plates are complete and readable for one, two and four players" (views.all fun (n,w,h,s) => (hud n w h s true).faults look {pad := 2, scale := s} == [] && tv.small style s == []),
    .sample "No plate covers the road ahead" (views.all fun (n,w,h,s) => roadFree (hud n w h s true)),
    .sample "The colors of the three charges differ in each kind of color vision" (style.confused [("amber","sky"),("sky","ember"),("amber","ember")] 16 == [])]⟩,
  ⟨17,"Sound",[``sounds,``pitch],[
    .sample "The own engine and each warning play with 12 voices" ((voices.frames true sounds).all fun f => f.interrupted.all (·.task ≤ 1) && f.rejected.all (·.task ≤ 1)),
    .sample "The engine gets higher with the speed and stays below two octaves" ((List.range 27).all (fun v => pitch v.toFloat < pitch (v+1).toFloat) && pitch 27.5 ≤ 4*pitch 0)]⟩,
  ⟨18,"Motion",[``spinClip,``hopClip],[
    .sample "The spin ends when the control returns, and the hop ends before the first charge" (spinClip.fits (rules.spin*60).toUInt64.toNat 5 && hopClip.fits 12 3)]⟩,
  ⟨19,"First race",[``quay,``flow],[
    .sample "The first course teaches the corner, the parcel and the slide one after another" (lessons quay)]⟩,
  ⟨20,"Progress",[``office,``career],[
    .sample "A player owns everything after 40 to 70 races and never waits for more than eight races" (game.ownsAll),
    .sample "Each thing in the office can be bought" (office.stuck == [])]⟩,
  ⟨21,"Time trial",[``medal],[
    .sample "Each medal is harder than the one below, and a novice gets none" (game.medals)]⟩,
  ⟨22,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time" ((game.flow.clashes measures).isEmpty)]⟩]

def topics : List Brief.MapTopic := Brief.RacingTopic.circuits ++ Brief.RacingTopic.karts ++ Brief.RacingTopic.cup ++ Brief.RacingTopic.splitScreen ++ Brief.RacingTopic.online ++ Brief.MapTopic.direction

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (courses.map (·.main.road),rules,karts,drivers)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Knows each course by one picture and one corner.",[
    .limit "Each road ends where it begins, and each piece has a length" (.derived [``Course.of?] "A lap needs a closed road. The length of 450 to 950 meters gives 20 to 45 seconds for a lap."),
    .limit "No two parts of a road touch" (.derived [``Lane.crossings] "Two karts must not meet on parts of the road that belong to different places of a lap, and the rails of two parts must not cross."),
    .limit "Three karts fit side by side on each main road, and two fit on each other way" (.derived [``karts,``items] "A kart is 1.4 meters wide. Somebody must pass while two others fight, and a trap needs a way around it."),
    .limit "Each kart holds the middle of each corner with a slide at 80 percent of its top speed" (.fitted "The first wish was 90 percent. The corners of the attic did not allow it."),
    .limit "Two courses always differ clearly" (.assumed "Four courses are few, so none may feel like another one. Only the scale of the measure is a guess.")],[]⟩,
  ⟨2,"Never falls out of the world.",[
    .limit "The solids are valid" (.derived [``level] "The simulation of faulty solids has no meaning."),
    .limit "The search finds no hole in the rails of any course" (.derived [``gates] "A gate finds a cut only later, so the rail must stop the kart first.")],[]⟩,
  ⟨3,"Trusts the lap counter.",[
    .limit "Two laps count with all gates and do not count with a missed gate" (.derived [``gates] "A gate is there so that a lap without it does not count.")],[]⟩,
  ⟨4,"Keeps a cell for the fork and feels clever.",[
    .limit "Each shortcut costs time without a tool and wins time with a cell" (.assumed "The fork must be a question about the tool in the hand. A third of a second is a gap that decides a place."),
    .limit "At least four gates stand on each course, and none lies on a part that a shortcut leaves out" (.derived [``quay,``dunes] "A driver on a shortcut must not lose the lap. Four gates leave no half lap without a check.")],["Only the time decides. The simulation does not show whether a player sees the fork."]⟩,
  ⟨5,"Chooses the kart by its feeling.",[
    .limit "At least two karts are the best on some course, and the worst kart loses at most one and a half seconds in a lap" (.assumed "A choice of the kart needs more than one good answer, and nobody should lose sight of the others by a wrong one."),
    .limit "Each kart wins 15 to 35 of 100 races among equal drivers" (.derived [``karts] "Four equal karts win 25 races each. The limits leave ten races for chance on both sides.")],[]⟩,
  ⟨6,"Slides because it is fun and because it is fast.",[
    .limit "The slide wins half a second in each lap of the three short courses" (.fitted "The first wish was all four courses. Kite Dunes failed and left the list."),
    .limit "Sliding from side to side on a straight road is never faster" (.derived [``charges] "The slide belongs to corners. A gain on a straight would make it a duty everywhere."),
    .limit "Boosts do not add up, and no kart is faster than 32 meters per second" (.fitted "The greatest speed with full help came out at 31 meters per second, and the limit followed.")],[]⟩,
  ⟨7,"Looks for the line and finds a tenth in each lap.",[
    .limit "The best line wins a second in each lap against the middle of the road" (.fitted "The first wish was half a second. The result was more than a second.")],[]⟩,
  ⟨8,"Beats a driver, then meets the next one.",[
    .limit "Each level of the drivers is at least 0.2 seconds faster in a lap than the level below" (.fitted "The first wish was half a second. The regular driver and the ace were nearer to each other."),
    .limit "The help for new players saves two seconds in each lap" (.fitted "The help saved more than two seconds on each course, and the limit followed.")],[]⟩,
  ⟨9,"Laughs about a hit and plans the answer.",[
    .limit "Each place has 100 percent, and the strong tools become more frequent toward the back" (.fitted "The first wish was a change of at most 15 percent. The tacks of the leader fall by 20."),
    .limit "The leader gets no attack that flies forward" (.derived [``items] "Nobody drives ahead of the leader, so such a tool has no target there."),
    .limit "Each driver has time to answer a gull" (.derived [``drivers,``items] "The warning must be longer than the slowest reaction and 0.2 seconds for the hand."),
    .limit "A hit costs one and a half to two and a half seconds, and a fall costs at most four" (.assumed "A hit must cost a place and not the race. Eight karts arrive within about 14 seconds, so two seconds are one place."),
    .limit "Nobody is without control for more than four seconds" (.assumed "Four seconds without control are about a tenth of a lap. More feels like a pause of the game.")],[]⟩,
  ⟨10,"Wins by skill and tells a story about luck.",[
    .limit "The aces win 50 to 90 of 100 races, and somebody else wins too" (.fitted "The first wish was 60. One of three new sets of seeds gave 59, so it became 50."),
    .limit "The leader before the last lap wins 50 to 85 of 100 races" (.assumed "Below one half the lead would be worth nothing, and above 85 the last lap would be a parade."),
    .limit "A driver who waits at the back for strong tools wins fewer races than the fair share of one in eight" (.fitted "The first wish was one in 20 races. New seeds came up to this number, so the fair share of eight equal drivers became the limit.")],[]⟩,
  ⟨11,"Sees another kart in each lap.",[
    .limit "In half of the races the last kart arrives at most 14 seconds after the first one" (.fitted "The first wish was 18 seconds. The result was near 11 seconds, and the limit followed."),
    .limit "The help at the back shortens this time by a second in the mean of pairs of races with and without help" (.fitted "The first wish was half a second between two medians. It also passed for a help of one percent, so the mean of pairs replaced it."),
    .limit "Every kart arrives" (.derived [``world] "The crane exists so that a fall never ends a race.")],["A player can feel the help as unfair. No number here shows it."]⟩,
  ⟨12,"Counts points before the last race.",[
    .limit "The points fall with each place, and a tie has an order" (.derived [``cup] "A better place must count more."),
    .limit "Half of the cups are open before the last race" (.assumed "The last race needs a question. A clear winner in the other half shows that skill counts.")],[]⟩,
  ⟨13,"Blames the gull and not the network.",[
    .limit "A throw counts as the thrower saw it with a delay of 267 milliseconds, and not with a longer one" (.derived [``online] "Eight ticks of 30 in a second are 267 milliseconds.")],["The model has no network."]⟩,
  ⟨14,"Sees the corner in time.",[
    .limit "The driver sees each corner at least one second before it at the greatest speed, in the view of one, two and four players" (.fitted "The first wish was 1.4 seconds at 27.5 meters per second. The S-bend of the quay gave less, and the help makes karts faster."),
    .limit "The kart hides less than eight meters of the road" (.assumed "At top speed eight meters are a third of a second. A trap in this part of the road was visible long before."),
    .limit "The view opens by at most 20 degrees in a second" (.assumed "A fast change of the angle can make people sick. The number is a careful guess and needs a play test."),
    .limit "The camera turns at most 90 degrees in a second, and with less motion at most 70" (.fitted "The result was 82 and 67 degrees on the attic, and the limits followed.")],[]⟩,
  ⟨15,"Finds each button without a look.",[
    .limit "No finger has two tasks at the same time, with two hands and with one hand" (.derived [``moments,``twoHands,``oneHand] "One finger cannot hold two buttons in one moment.")],["No person has tried the buttons."]⟩,
  ⟨16,"Reads place and tool with one glance.",[
    .limit "The plates are complete and readable for one, two and four players" (.derived [``hud,``style,``views] "The rules of the style and the smallest visual angle of the television must hold in each view."),
    .limit "No plate covers the road ahead" (.derived [``hud,``views] "The driver looks at the middle of the picture."),
    .limit "The colors of the three charges differ in each kind of color vision" (.derived [``style,``charges] "The lamp shows the charge by its color, so three charges need three colors that nobody mixes up.")],[]⟩,
  ⟨17,"Hears the gull before it arrives.",[
    .limit "The own engine and each warning play with 12 voices" (.derived [``sounds,``voices] "A driver answers by ear to a warning and to the own engine."),
    .limit "The engine gets higher with the speed and stays below two octaves" (.assumed "The ear should read the speed. More than two octaves would sound like a toy.")],[]⟩,
  ⟨18,"Knows by the picture when the control returns.",[
    .limit "The spin ends when the control returns, and the hop ends before the first charge" (.derived [``rules,``charges] "The clip shows how long the driver has no control and when the slide begins.")],[]⟩,
  ⟨19,"Slides in the first race.",[
    .limit "The first course teaches the corner, the parcel and the slide one after another" (.derived [``quay,``flow] "The beats teach one skill after another. A second and a half are 25 meters for a new player.")],[]⟩,
  ⟨20,"Wants one more stamp.",[
    .limit "A player owns everything after 40 to 70 races and never waits for more than eight races" (.assumed "Ten to fifteen cups are some evenings of play. Eight races are two cups without a present."),
    .limit "Each thing in the office can be bought" (.derived [``office] "A price that nobody can pay is a mistake.")],[]⟩,
  ⟨21,"Hunts the gold medal.",[
    .limit "Each medal is harder than the one below, and a novice gets none" (.derived [``medal,``drivers] "Each medal is the time of the next better driver.")],[]⟩,
  ⟨22,"Breathes after each race.",[
    .limit "Each beat has a time, a role and a strain" (.derived [``flow] "The check of the flow needs these values."),
    .limit "The simulation contradicts no time" (.derived [``measures] "The time of a beat must fit between the best and a new driver.")],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

/-! ## Drafts that failed. Each check must reject one. -/

/-- The four karts with another slide. -/
def sliding (f : Slide → Slide) : List Vehicle := karts.map fun k => {k with slide := k.slide.map f}
/-- The first shortcut on the quay had only a little sand. Everybody took it. -/
def firstQuay : Course := course "Quay Ring" quayRoad 0 7 [⟨4,4,[go 4 9,tagged "sand" 8,go 48 8,arc 30 60 9,go 20 11],(2,4)⟩] [70,190,330,470] [30]
/-- The quay with one corner that turns ten degrees too far, and the quay as a lane for one kart. -/
def bentQuay : Course := course "Quay Ring" (quayRoad.set 1 (arc 30 100 15)) 0 7
def thinQuay : Course := course "Quay Ring" (quayRoad.map fun p => {p with width := 5}) 0 7
def atticRoad (long far near : Float) : List Piece := [go 60 13,arc 15 180 12,go long 10,arc 15 (-180) 12,go far 10,arc 14 180 12,go 82 11,arc near 90 11,go 40 11,arc near 90 12,go 20 13]
/-- The start and the end of the first attic crossed two other parts. -/
def firstAttic : Course := course "Attic Alley" [go 60 13,arc 15 180 12,go 100 10,arc 15 (-180) 12,go 60 10,arc 14 180 12,go 20 11,arc 16 90 11,go 40 11,arc 16 90 12,go 20 13] 0 8 [] [50,180,330]
/-- The last two corners of this attic are too tight for a slide. -/
def tightAttic : Course := course "Attic Alley" (atticRoad 60 35 10) 0 8
def fastExpress : List Vehicle := karts.map fun k => if k.name == "Express" then {k with top := 23.5} else k
/-- The last places get a boost that nobody can stop, and it lasts for 14 seconds. -/
def greedy : List Item := [⟨"cell",.boost 1.9,[50,50,50,50,50]⟩,⟨"bell",.shield,[50,50,50,50,50]⟩,⟨"express",.sure 14,[0,0,0,0,0,100,100,100]⟩]
def changed (name : String) (f : Item → Item) : Rules := {rules with items := items.map fun i => if i.name == name then f i else i}
/-- The four drivers with a change for one of them. -/
def crew (name : String) (f : Driver → Driver) : List Driver := drivers.map fun d => if d.name == name then f d else d

/-- Faulty versions of the design without random races. Each one goes to the same question as the design. -/
def faults : List (String × Bool) := [
  ("Each road ends where it begins, and each piece has a length",({courses := [bentQuay]} : Game).closed),
  ("No two parts of a road touch",({courses := [firstAttic]} : Game).apart),
  ("Three karts fit side by side on each main road, and two fit on each other way",({courses := [thinQuay]} : Game).wide),
  ("Each kart holds the middle of each corner with a slide at 80 percent of its top speed",({courses := [tightAttic]} : Game).holds),
  ("Two courses always differ clearly",({courses := [firstQuay,quay]} : Game).differ),
  ("The solids are valid",({level := fun c => {level c with runner := {(level c).runner with height := 0}}} : Game).solid),
  ("The search finds no hole in the rails of any course",({courses := [quay], open_ := [13]} : Game).tightRails),
  ("Two laps count with all gates and do not count with a missed gate",({known := (· - 1)} : Game).counted),
  ("Each shortcut costs time without a tool and wins time with a cell",({courses := [firstQuay]} : Game).fairWays),
  ("At least four gates stand on each course, and none lies on a part that a shortcut leaves out",({parts := 4} : Game).gated),
  ("At least two karts are the best on some course, and the worst kart loses at most one and a half seconds in a lap",({karts := fastExpress} : Game).manyBest),
  ("The slide wins half a second in each lap of the three short courses",({karts := sliding ({· with scrub := 0.75, levels := []})} : Game).slidePays),
  ("Sliding from side to side on a straight road is never faster",({karts := sliding ({· with levels := [(1,0.35),(1.8,0.8),(2.8,1.4)]})} : Game).noSnake),
  ("Boosts do not add up, and no kart is faster than 32 meters per second",({rules := {rules with help := 0.3}} : Game).capped),
  ("The best line wins a second in each lap against the middle of the road",({courses := [thinQuay]} : Game).linePays),
  ("Each level of the drivers is at least 0.2 seconds faster in a lap than the level below",({drivers := crew "casual" fun d => {Driver.regular with name := d.name}} : Game).ladder),
  ("The help for new players saves two seconds in each lap",({helped := {helped with trust := 0.8, share := 0.3}} : Game).helps)]
def faults2 : List (String × Bool) := [
  ("Each place has 100 percent, and the strong tools become more frequent toward the back",({rules := {rules with items := items.map fun i => {i with weights := i.weights.reverse}}} : Game).oddsRise),
  ("The leader gets no attack that flies forward",({rules := changed "gull" fun i => {i with weights := [10,15,30,35,35,30,20,10]}} : Game).calmLeader),
  ("Each driver has time to answer a gull",({rules := changed "gull" fun i => {i with effect := .shot 42 1 110}} : Game).warnedShots),
  ("A hit costs one and a half to two and a half seconds, and a fall costs at most four",({rules := {rules with spin := 2}} : Game).hitPrice),
  ("The driver sees each corner at least one second before it at the greatest speed, in the view of one, two and four players",({camera := {camera with up := 0.9, tall := 25}} : Game).warned),
  ("The kart hides less than eight meters of the road",({camera := {camera with up := 2}} : Game).clearRoad),
  ("The camera turns at most 90 degrees in a second, and with less motion at most 70",({quiet := {quiet with lag := 0}} : Game).calmCamera),
  ("A player owns everything after 40 to 70 races and never waits for more than eight races",({office := {office with items := office.items.map fun i => {i with prices := i.prices.map (3*·)}}} : Game).ownsAll),
  ("Each medal is harder than the one below, and a novice gets none",({drivers := crew "ace" ({· with trust := 0.85})} : Game).medals),
  ("The simulation contradicts no time",(({flow := {flow with beats := flow.beats.map fun b => {b with seconds := 200}}} : Game).flow.clashes measures).isEmpty)]
/-- Faulty versions whose question reads random races. They use seeds from `first` on, so other seeds can test the power of each question. -/
def luckyFaults (first : Nat) : List (String × Bool) :=
  let again (g : Game) (runs : Nat := 40) : Game := {g with first, runs}
  [("Each kart wins 15 to 35 of 100 races among equal drivers",fairKarts (again {garage := seats (fun i => fastExpress[i%4]?.getD default) fun _ => .regular}).shop),
  ("Nobody is without control for more than four seconds",control (again {rules := {rules with world := {world with crane := 5}}}).field),
  ("The aces win 50 to 90 of 100 races, and somebody else wins too",acesWin (again {club := seats (fun _ => sorter) fun i => {Driver.regular with name := (drivers[i%4]?.getD default).name}}).field),
  ("The leader before the last lap wins 50 to 85 of 100 races",leaderHolds (again {rules := {rules with help := 1, far := 60}}).field),
  ("A driver who waits at the back for strong tools wins fewer races than the fair share of one in eight",lurkerLoses (again {rules := {rules with items := greedy}}).waiting),
  ("In half of the races the last kart arrives at most 14 seconds after the first one",together (again {club := seats (fun _ => sorter) fun i => if i%4 == 0 then {Driver.novice with trust := 0.6} else drivers[i%4]?.getD default}).field),
  ("Every kart arrives",arrive (again {rules := {rules with world := {world with over := false, runup := 5}}}).field),
  ("The help at the back shortens this time by a second in the mean of pairs of races with and without help",let g := again {rules := {rules with help := 0.01}} 80; helpWorks g.field g.plain),
  ("Half of the cups are open before the last race",let g := again {cup := {cup with places := [90,9,7,5,4,3,2,1]}, club := seats (fun _ => sorter) fun i => if i == 0 then .ace else .novice}; openCups g.cup g.field)]

set_option maxHeartbeats 0 in
run_cmd do
  let rows := brief
  guardBrief (List.range' 1 22) rows
  -- Slow checks get a faulty version of the design in place of many small changes.
  guardBriefSamples rows ``brief (tries := 60) (broken := faults ++ faults2 ++ luckyFaults 90000)
  guardBriefMap rows topics [("Courses",[1]),("Course as solids",[2]),("Rounds and checkpoints",[3]),("Sight of the corners",[14]),("Vehicles",[5]),("Racing line",[7]),("Skill of the drivers",[8]),("Skill and luck",[10]),("Controls",[15]),("Interface",[16]),("Sound",[17]),
    ("Comfort",[14]),("First race",[19]),("Progress",[20]),("Slide and boost",[6]),("Shortcuts",[4]),("Items",[9]),("Chain of hits",[9]),("Catch-up",[11]),("Waiting at the back",[10]),("Points of a cup",[12]),("Split screen",[14,16]),("Delay and equal results",[13]),("Flow of play",[22])]
  guardBriefFlow aims 22 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 22)

end GamelibTest.DynamoPost
