import Gamelib.Space.Blockout.Rumble.Contest
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Bolster Bash | Eight stuffed toys throw each other out of the night

At night the toys of a closed warehouse fight for the only warm bed. Eight players hit, grab, carry and throw each other in five arenas. Each arena has its own danger that ends the round.
A match has five rounds, and the last one counts twice. In a team round two teams carry lanterns to their boats.

Lengths are meters and masses are kilograms. The players of the simulation follow simple rules: they go to the nearest toy, hit, grab and throw over the nearest edge.
They do not bluff, hide or make pacts. So the rates compare versions of the design. They do not predict real players. The model has upright bodies without limbs, so only the game engine can show
whether the wobbly bodies are fun.
-/
namespace GamelibTest.BolsterBash
open Gamelib Blockout Rumble Gamelib.DesignDoc
open Solid (box)

/-! ## Toys. Tweed is the measure for the others. -/

def jab : Blow := {name := "jab", reach := 0.9, daze := 17, push := 80, effort := 6}
def kick : Blow := {name := "kick", reach := 1, daze := 12, push := 300, windup := 0.45, recover := 0.6, effort := 22, stagger := 0.6, lift := 0.35, lunge := 3}
def butt : Blow := {name := "headbutt", reach := 0.6, daze := 38, push := 60, windup := 0.5, recover := 0.7, effort := 18}
/-- Heavy and strong, but slow and soon dizzy. -/
def moss : Brawler := {name := "Moss", body := {mass := 82, speed := 4.2, radius := 0.42}, strength := 84, wits := 66, breath := 11, blows := [
  {jab with windup := 0.3, daze := 16, push := 72},{kick with daze := 13, push := 250},{butt with windup := 0.6, daze := 40}]}
/-- The toy for the first match. -/
def tweed : Brawler := {name := "Tweed", body := {mass := 62, speed := 5}, strength := 80, blows := [jab,kick,butt]}
/-- Hits the head hard. -/
def cork : Brawler := {name := "Cork", body := {mass := 55, speed := 5.3}, strength := 80, wits := 110, blows := [
  {jab with daze := 26, push := 84},{kick with daze := 17, push := 325},{butt with daze := 64}]}
/-- Light and fast, with a long flying kick. -/
def pip : Brawler := {name := "Pip", body := {mass := 49, speed := 5.8, radius := 0.32}, strength := 81, wits := 124, breath := 22, blows := [
  {jab with windup := 0.2, daze := 29, push := 98},{kick with push := 418, lunge := 4, windup := 0.35, daze := 18},{butt with daze := 56}]}
def toys : List Brawler := [moss,tweed,cork,pip]

/-! ## Weapons -/

def pin : Weapon := {name := "rolling pin", blow := {name := "pin", reach := 1.2, degrees := 80, daze := 50, push := 120, windup := 0.5, recover := 0.6, effort := 12}, uses := 2}
def paddle : Weapon := {name := "paddle", blow := {name := "paddle", reach := 1.5, degrees := 120, daze := 12, push := 400, windup := 0.5, recover := 0.6, effort := 14, lift := 0.3, stagger := 0.6}, uses := 4}
def gun : Weapon := {name := "cork gun", blow := {name := "cork gun", reach := 8, degrees := 16, daze := 26, push := 240, windup := 0.6, recover := 0.9, effort := 6, single := true}, uses := 5, pace := 0.9}

/-! ## Arenas -/

def ring8 (x y : Float) : Array Vec := (Array.range 8).map fun i => let a := radians (45*i.toFloat + 22.5); ⟨x*a.cos,y*a.sin,0⟩
def drops (l : List (Weapon × Float × Float)) (first every : Float) : List Drop := l.zipIdx.map fun ((weapon,x,y),i) => {weapon,at_ := ⟨x,y,0⟩,first := first + 2*i.toFloat,every}

/-- A knockout is short, so that a toy far from an edge often wakes up in time. -/
def nap : Sleep := {base := 3, more := 1, most := 6, wake := 0.7, shield := 2.5}

/-- A wet deck that rolls. Rails protect the sides of the middle. The stern and the bow break off, and then the sea rises. -/
def ferry : Rumble :=
  let roll : Drive := .swing ⟨1,0,0⟩ 12 9
  let part (name : String) (x0 x1 : Float) (gone : Option Float) : Solid := {box name ⟨(x0+x1)/2,0,-0.5⟩ ⟨x1-x0,14,1⟩ with drive := roll, grip := 0.18, gone}
  let rail (name : String) (y : Float) : Solid := {box name ⟨0,y,0.4⟩ ⟨9,0.3,0.8⟩ with drive := .swing ⟨1,0,0⟩ 12 9 ⟨0,-y,-0.9⟩}
  {name := "Ferry", starts := ring8 8 4, sleep := nap
   level := {solids := #[part "stern" (-14) (-5) (some 35),part "middle" (-5) 5 none,part "bow" 5 14 (some 55),rail "north rail" 6.8,rail "south rail" (-6.8)], tick := 0.05, floor := -6, calm := 65, rise := 0.18}
   drops := drops [(paddle,-2,0),(pin,2,0)] 6 18}

/-- Two tracks cross the yard. A long train comes on each of them in turn, first after eleven seconds. -/
def yard : Rumble :=
  let train (name : String) (y way wait : Float) : Solid := {box name ⟨-45*way,y,1.4⟩ ⟨12,2.4,2.6⟩ with
    drive := .path #[{},⟨90*way,0,0⟩,⟨90*way,0,-30⟩,⟨0,0,-30⟩] 24
    wait
    hurts := true}
  {name := "Switchyard", starts := ring8 8 5.5, sleep := nap
   level := {solids := #[box "yard" ⟨0,0,-0.5⟩ ⟨24,17,1⟩,train "north train" 4 1 8,train "south train" (-4) (-1) 20,box "signal" ⟨0,0,1⟩ ⟨0.6,0.6,2⟩], tick := 0.05, floor := -6}
   storm := some {ends := [⟨0,4,0⟩,⟨0,-4,0⟩], wide := 16, narrow := 0, first := 35, last := 85, bear := 4}
   drops := drops [(pin,3,0),(gun,-3,0)] 6 18}

/-- Plates of ice sink one after the other, from the shore to the middle. -/
def pond : Rumble :=
  let plate (i j : Int) : Solid :=
    let far := max i.natAbs j.natAbs
    let k := min ((i+2)*5+(j+2)).toNat (24-((i+2)*5+(j+2)).toNat)
    {box s!"plate {i} {j}" ⟨.ofInt i*4.6,.ofInt j*4.6,-0.25⟩ ⟨4.6,4.6,0.5⟩ with
      grip := 0.09
      gone := if far = 2 then some (18 + (k*5 % 8).toFloat*3) else if far = 1 then some (48 + (k*3 % 4).toFloat*6) else some 90}
  {name := "Pond", starts := ring8 7 7, sleep := nap
   level := {solids := (([-2,-1,0,1,2] : List Int).flatMap fun i => ([-2,-1,0,1,2] : List Int).map (plate i)).toArray, tick := 0.05, floor := -5}
   drops := drops [(paddle,2,0),(gun,-2,0)] 6 18}

/-- Wind sweeps the roof. It grows until nobody can stand. -/
def roof : Rumble :=
  {name := "Roof", starts := ring8 6 5, sleep := nap
   level := {solids := #[box "roof" ⟨0,0,-0.5⟩ ⟨18,18,1⟩,box "west wall" ⟨-8.8,0,0.5⟩ ⟨0.4,9,1⟩,box "east wall" ⟨8.8,0,0.5⟩ ⟨0.4,9,1⟩,box "chimney" ⟨0,0,1⟩ ⟨2,2,2⟩], tick := 0.05, floor := -8}
   gusts := [{drift := ⟨2.2,-0.6,0⟩, first := 10, every := 14, lasts := 3},{drift := ⟨-2.6,2,0⟩, first := 45, every := 9, lasts := 3},{drift := ⟨2,-7,0⟩, first := 75, every := 6, lasts := 4}]
   drops := drops [(pin,3,-3),(paddle,-3,3)] 6 18}

/-- Snow closes in on a plateau with a few rocks. -/
def plateau : Rumble :=
  {name := "Plateau", starts := ring8 9 9, sleep := nap
   level := {solids := #[{name := "plateau", shape := .cylinder 13 2, at_ := ⟨0,0,-1⟩},box "rock 1" ⟨4,3,0.6⟩ ⟨2,1.5,1.2⟩,box "rock 2" ⟨-5,-2,0.6⟩ ⟨1.5,2.5,1.2⟩], tick := 0.05, floor := -8}
   storm := some {ends := [⟨6,-4,0⟩,⟨-6,4,0⟩,⟨0,7,0⟩,⟨0,-7,0⟩], wide := 20, narrow := 0, first := 10, last := 65, bear := 4}
   drops := drops [(gun,0,0),(pin,0,3),(paddle,0,-3)] 6 18}

def arenas : List Rumble := [ferry,yard,pond,roof,plateau]
/-- Eight players with random toys. -/
def mixed (_ : Nat) (d : Lab.Dice) : Array Seat := ((List.range 8).foldl (init := (#[],d)) fun (out,d) _ =>
  let (k,d) := d.roll 4
  (out.push {fighter := toys.getD k tweed},d)).1

/-! ## Team round and match -/

/-- Two teams carry lanterns from the middle to their boats. Two pits lie beside the middle. -/
def harvest (ahead : Array Nat := #[]) (need : Nat := 9) : Rumble :=
  let slab (name : String) (x0 x1 y0 y1 : Float) : Solid := box name ⟨(x0+x1)/2,(y0+y1)/2,-0.5⟩ ⟨x1-x0,y1-y0,1⟩
  {name := "Lanterns", starts := #[⟨-11,-4,0⟩,⟨11,4,0⟩,⟨-11,0,0⟩,⟨11,0,0⟩,⟨-11,4,0⟩,⟨11,-4,0⟩,⟨-9,-2,0⟩,⟨9,2,0⟩], sleep := nap
   level := {solids := #[slab "west" (-14) (-7) (-8) 8,slab "east" 7 14 (-8) 8,slab "path" (-7) 7 (-4) 4,slab "west shore" (-3) 3 (-8) (-4),slab "east shore" (-3) 3 4 8], tick := 0.05, floor := -6}
   goal := .haul ([-3,-1.5,0,1.5,3].flatMap fun y => [⟨-1.2,y,0⟩,⟨0,y,0⟩,⟨1.2,y,0⟩]) #[⟨⟨-12,0,1⟩,⟨3,6,4⟩⟩,⟨⟨12,0,1⟩,⟨3,6,4⟩⟩] 50 need 5 ahead, time := 150}
/-- Seats of two teams. Seats with even numbers belong to the west. `help` changes the wits and the strength of the smaller team. -/
def teams (west east : Nat) (help : Float) (_ : Nat) (d : Lab.Dice) : Array Seat :=
  let small := min west east
  -- The seats alternate, so a missing player leaves the last seats of the team.
  let order := (List.range (2*max west east)).filter fun i => i/2 < (if i % 2 = 0 then west else east)
  (order.foldl (init := (#[],d)) fun (out,d) i =>
    let (k,d) := d.roll 4
    let f := toys.getD k tweed
    let own := if i % 2 = 0 then west else east
    (out.push {fighter := if own = small && west != east then f.scale help help else f,team := some (i % 2), start := some i},d)).1
/-- The last round counts twice, so that more players still have a chance. -/
def points : PointMatch := {places := [6,4,3,2,1], rounds := 5, boost := 2, countback := true}
/-- A player who starts today: late, inexact, careless and sometimes lost. -/
def beginner : Pilot := {delay := 0.5, aim := 35, care := 65, finish := 40, grab := 8, wild := 15}
/-- The toy of a beginner wears a pillow for the first ten matches. The number multiplies the wits and the energy.
Without it a beginner won 3 to 4 of 100 rounds, and one of four sets of seeds could not exclude less than 2. -/
def pillow : Float := 1.3
/-- Player 0 is a beginner among seven practiced players. -/
def withBeginner (n : Nat) (d : Lab.Dice) : Array Seat := (mixed n d).modify 0 fun s => {s with pilot := beginner, fighter := s.fighter.scale pillow 1}
/-- In `grudge` of 100 decisions all players go for the leader of the match. -/
def spiteful (grudge n : Nat) (d : Lab.Dice) : Array Seat := (mixed n d).map fun (s : Seat) => ({fighter := s.fighter, pilot := {grudge}} : Seat)

/-! ## Rounds that several checks share -/

abbrev Game := Array Seat × Round
/-- The first seed. The search for the numbers of the toys used the seeds from 7000 to 7059. Changes by hand also looked at the seeds from 20000 and from 320000 on.
The checks of rounds, teams and matches gave the same answers with the seeds from 420000 and from 440000 on, which no change used. -/
def seed : Nat := 20000
/-- The arguments keep the arenas and the numbers of runs visible for drafts. -/
def games (l : List Rumble) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat := mixed) : List (List Game) := l.map fun a => play a runs cast seed
def field : List (List Game) := games arenas 800
def rounds (l : List (List Game)) : List Round := l.flatten.map (·.2)

/-! ## Checks. Each one takes the rounds, so that a draft can fail it. -/

/-- A toy that neither hits nor grabs. -/
def meek : Seat := {fighter := {tweed with blows := [{jab with effort := 1000}]}, pilot := {grab := 0, finish := 0, care := 100}}
/-- Eight peaceful toys. Only the arena can end this round. -/
def ends (l : List Rumble) : Bool := l.all fun a => (play a 8 (fun _ _ => (Array.range 8).map fun _ => meek) seed).all fun g => !g.2.stalled
/-- Nine of ten rounds take between ten and ninety seconds, and no round reaches the time limit. -/
def lengthy (l : List (List Game)) : Bool := l.all fun g => 9/10 ≤ Lab.within 10 90 (lengths (g.map (·.2))) && g.all (!·.2.stalled)
/-- Players throw each other out, and own mistakes stay below 30 of 100 exits. -/
def fights (l : List (List Game)) : Bool := l.all fun g =>
  let c := causes (g.map (·.2)); 6/10 ≤ share c.beaten c.all && share c.slip c.all ≤ 3/10
/-- A fair start wins one of eight rounds. -/
def fair : Lab.Band := ⟨1/20,1/4⟩
def startsFair (l : List (List Game)) : Bool := l.all fun g => Lab.uneven (g.map fun x => x.2.table id) (List.range 8) fair == []
def names : List String := toys.map (·.name)
def toyTable (g : List Game) : List (Lab.Table String) := g.map fun x => x.2.table fun i => ((x.1[i]?).map (·.fighter.name)).getD ""
def rate (g : List Game) : String → String → Rat := let t := toyTable g; Lab.outlast t
/-- The chance to outlast another toy, in each arena and in all of them. -/
def inArena : Lab.Band := ⟨33/100,67/100⟩
def inAll : Lab.Band := ⟨40/100,60/100⟩
def toysFair (l : List (List Game)) : Bool :=
  l.all (fun g => Lab.unmet (toyTable g) names == [] && Lab.lopsided names (rate g) inArena == []) &&
    let all := rate l.flatten; Lab.lopsided names all inAll == [] && Lab.uncountered names all (55/100) == [] && Lab.outclassed names all (42/100) == []
def weapons : List String := [pin.name,paddle.name,gun.name]
/-- Knockouts and exits for each owner, over all arenas. -/
def worth (l : List (List Game)) (w : String) : Rat := (((yields (rounds l)).find? (·.weapon == w)).map (·.worth)).getD 0
/-- Each weapon helps, and the best one is worth at most twice the weakest one. -/
def weaponsFair (l : List (List Game)) : Bool :=
  let v := weapons.map (worth l); v.all (3/10 ≤ ·) && v.all fun x => v.all fun y => x ≤ 2*y
/-- A toy wakes up in the round after at least a fifth of the knockouts, some winners were knocked out before, and no toy goes down four times in a row. -/
def wakes (l : List (List Game)) : Bool :=
  let r := rounds l
  1/5 ≤ revival r && share (r.countP (·.rose)) r.length ≥ 1/10 && r.all (·.chain < 4)
def waits (l : List (List Game)) : List Nat := (rounds l).flatMap fun r => r.waits.map whole
def shortWaits (l : List (List Game)) : Bool := (Lab.quantile 50 (waits l)).any (· ≤ 30) && (Lab.quantile 95 (waits l)).any (· ≤ 70)

def cup (cast : Nat → Lab.Dice → Array Seat) (runs : Nat := 160) : List (List PointMatch.Row) := (contests arenas points runs cast seed).map (·.2)
def won (rows : List PointMatch.Row) : Rat := share (rows.countP (·[0]? == some 0)) rows.length
/-- A beginner wins 2 to 12 of 100 rounds. A fair share is 12.5. -/
def beginnerBand : Lab.Band := ⟨2/100,12/100⟩
def learns (l : List (List PointMatch.Row)) : Bool :=
  let rows := l.flatten; beginnerBand.judge (rows.countP (·[0]? == some 0)) rows.length == .inside
def stories (m : PointMatch) (l : List (List PointMatch.Row)) : List PointMatch.Story := l.map (m.story 8)
/-- Few players watch the last round without a chance, each match has a winner, and a third of the winners did not lead after two rounds. -/
def open_ (m : PointMatch) (l : List (List PointMatch.Row)) : Bool :=
  let s := stories m l
  (Lab.quantile 50 (s.map (·.idle))).any (· ≤ 2) && s.all (·.winner.isSome) && 1/3 ≤ share (s.countP (0 < ·.half)) s.length
/-- How often the only leader wins the next round. -/
def crowned (l : List (List PointMatch.Row)) : Rat :=
  let next := l.flatMap fun rows => (List.range' 1 4).filterMap fun k => (points.leader? 8 (rows.take k)).map fun i => (rows[k]?).bind (·[i]?) == some 0
  share (next.countP id) next.length

/-- The share of rounds that the west wins, and the rounds that reach the time limit. -/
def teamRounds (west east : Nat) (help : Float) (ahead : Array Nat) (runs : Nat := 150) : Rat × Nat :=
  let l := (play (harvest ahead) runs (teams west east help) seed).map (·.2)
  (share (l.countP (·.won == some 0)) runs,l.countP (·.stalled))
/-- A team of three is twice as tough and strong and begins with one lantern. -/
def tough : Float := 2
def extra : Nat := 1

/-! ## Drafts that failed -/

/-- A yard with a high fence and without a danger. -/
def fenced : Rumble :=
  let wall (name : String) (x y wide deep : Float) : Solid := box name ⟨x,y,1⟩ ⟨wide,deep,2⟩
  {name := "Fenced yard", starts := ring8 7 7, sleep := nap, drops := plateau.drops
   level := {solids := #[box "yard" ⟨0,0,-0.5⟩ ⟨20,20,1⟩,wall "north" 0 10 20 0.5,wall "south" 0 (-10) 20 0.5,wall "east" 10 0 0.5 20,wall "west" (-10) 0 0.5 20], tick := 0.05}}
/-- The first storm left a circle of one meter. Peaceful toys stood in it until the time ended. -/
def smallCircle : Rumble := {plateau with storm := plateau.storm.map fun s => {s with narrow := 1}}
/-- The first toys had the same blows. The mass alone decided. -/
def firstToys (_ : Nat) (d : Lab.Dice) : Array Seat := ((List.range 8).foldl (init := (#[],d)) fun (out,d) _ =>
  let (k,d) := d.roll 4
  let body := (toys.getD k tweed).body
  (out.push {fighter := {tweed with name := (toys.getD k tweed).name, body, strength := body.mass*1.25}},d)).1
/-- The first rolling pin lasted six hits and ended each fight. -/
def firstPin (a : Rumble) : Rumble := {a with drops := a.drops.map fun d => if d.weapon.name == pin.name then {d with weapon := {pin with uses := 6, blow := {pin.blow with daze := 90, windup := 0.3}}} else d}
/-- A long sleep without a shield. -/
def longSleep (a : Rumble) : Rumble := {a with sleep := {base := 9, more := 2, most := 15, wake := 0.2, shield := 0}}
def firstPoints : PointMatch := {places := [5,3,2,1], rounds := 5}
def blind (_ : Nat) (_ : Lab.Dice) : Array Seat := (Array.range 8).map fun _ => {fighter := tweed, pilot := {care := 0}}

/-! ## Flow of one round. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Countdown", seconds := 5, role := .story, strain := 1, story := "The warehouse clock strikes twelve. There is one warm bed and eight cold toys.", art := ["clock strike","eight toys at the edge","dust in the light"]},
  {name := "First throw", seconds := 9, role := .teach, skill := "use an edge", strain := 4, reward := "a cheer of the crowd", art := ["cloth thump","seam squeak","short slow motion"]},
  {name := "Weapons fall", seconds := 12, role := .test, skill := "use an edge", strain := 5, reward := "a weapon", art := ["parachute","rolling pin","paddle","cork gun"]},
  {name := "Danger grows", seconds := 14, role := .twist, skill := "use an edge", strain := 6, reward := "a smaller field", art := ["train horn","ice cracks","wind sock","creaking deck","blue frost"]},
  {name := "Last two", seconds := 10, role := .twist, skill := "use an edge", strain := 8, reward := "the bed for one night", art := ["heartbeat","close camera","blanket"]},
  {name := "Points", seconds := 8, role := .rest, strain := 1, reward := "points for five places", story := "The winner pulls the blanket up. The others look for the next arena.", art := ["score board of buttons","yawn","soft bell"]}]}
/-- The times between two moments of each round, sorted. `exits` counts the players who have left. -/
def between (from_ until_ : Round → Option Float) (l : List Round) : Array Float :=
  (l.filterMap fun r => match from_ r,until_ r with | some a,some b => some (b-a) | _,_ => none).toArray.qsort (· < ·)
def exit_ (k : Nat) (r : Round) : Option Float := (r.out[k]?).map (·.2.1)
def measures (l : List Round) : List Flow.Measure :=
  let row (beat : String) (t : Array Float) : Flow.Measure := {beat, best := t[0]?, usual := t[t.size/2]?}
  [row "First throw" (between (fun _ => some 0) (exit_ 0) l),row "Weapons fall" (between (exit_ 0) (exit_ 3) l),
    row "Danger grows" (between (exit_ 2) (exit_ 5) l),row "Last two" (between (exit_ 5) (fun r => some r.time) l)]

/-! ## Brief -/

/-- A sleeping toy slides down the wet deck if the slope pulls harder than the grip holds. -/
def slides (a : Rumble) (degrees : Float) : Bool :=
  a.level.solids.all fun s => s.name.endsWith "rail" || 0.2*tweed.body.accel*s.grip < a.level.gravity*(radians degrees).sin
def lastWind : Vec := ((roof.gusts.getLast?).map (·.drift)).getD {}
def cupRows : List (List PointMatch.Row) := cup mixed
def fewer : Rat × Nat := teamRounds 3 4 tough #[extra,0]
def mirrored : Rat × Nat := teamRounds 4 3 tough #[0,extra]
def even : Rat × Nat := teamRounds 4 4 1 #[] 400
def shifted : List Rumble := [ferry,roof].map fun (a : Rumble) => {a with starts := a.starts.map (· + ⟨1,-1,0⟩)}

def brief : List (Brief Nat) := [
  ⟨1,"Toys",[``toys,``jab,``kick,``butt],[
    .sample "Everybody can lift everybody, but only Moss can lift Moss" (toys.all fun a => toys.all fun b => (b.body.mass ≤ a.strength) == (b.name != moss.name || a.name == moss.name)),
    .sample "A kick moves Pip more than twice as far as Moss" (2*kick.shoves moss.body < kick.shoves pip.body),
    .review "Build one toy in the engine first. Test whether players laugh at the wobble and still know why they fell."]⟩,
  ⟨2,"Arenas",[``arenas],[
    .sample "The solids, starts, storms and weapons are valid" (arenas.all fun a => a.level.issues == [] && (a.issues toys).all (· == .endless)),
    .sample "Each start is safe for four seconds" (arenas.all fun a => a.starts.all (a.level.keeps · 4))]⟩,
  ⟨3,"Dangers",[``ferry,``yard,``pond,``roof,``plateau],[
    .sample "The danger ends each round of eight peaceful toys" (ends arenas),
    .sample "A sleeping toy slides over the wet deck" (slides ferry 12),
    .sample "A train hits a toy that waits on a track, and nothing hits a toy between the tracks" (!yard.level.keeps ⟨4,4,0⟩ 20 && yard.level.keeps ⟨4,0,0⟩ 20),
    .sample "Ice makes a kick go twice as far" (2*kick.shoves tweed.body < kick.shoves tweed.body (grip := 0.09)),
    .sample "The last wind is faster than each toy" (toys.all fun f => f.body.speed < lastWind.length*60/f.body.mass),
    .review "Show each danger three seconds before it comes: a horn, cracks in the ice, a wind sock and frost on the screen."]⟩,
  ⟨4,"Length of a round",[``lengthy],[
    .sample "Nine of ten rounds take 10 to 90 seconds, and none reaches the time limit" (lengthy field)]⟩,
  ⟨5,"Ways to leave",[``fights],[
    .sample "Opponents cause at least 60 of 100 exits, and own mistakes at most 30" (fights field),
    .review "Ask players after a fall who threw them. If they do not know, make the last hit easier to see."]⟩,
  ⟨6,"Starts",[``fair,``ring8],[
    .sample "Each start wins between a twentieth and a quarter of the rounds" (startsFair field),
    .sample "This also holds after a shift of all starts by one meter in the two narrow arenas" (startsFair (games shifted 1000))]⟩,
  ⟨7,"Balance of the toys",[``inArena,``inAll,``toys],[
    .sample "No toy beats or loses to another one too often, in each arena and in all arenas" (toysFair field),
    .review "The simulated players do not use speed to dodge. Compare Pip with the others again after the first test with people."]⟩,
  ⟨8,"Weapons",[``pin,``paddle,``gun],[
    .sample "Each weapon helps, and none is worth more than twice as much as another one" (weaponsFair field)]⟩,
  ⟨9,"Knockouts",[``nap],[
    .sample "A fifth of the sleeping toys wake up in the round, one winner of ten was knocked out, and nobody sleeps four times in a row" (wakes field)]⟩,
  ⟨10,"Waiting",[``shortWaits],[
    .sample "Half of the losers wait at most 30 seconds, and 95 of 100 at most 70 seconds" (shortWaits field),
    .option "Players who are out throw small buttons at the toys. This is not part of the simulation."]⟩,
  ⟨11,"New players",[``beginner,``beginnerBand,``pillow],[
    .sample "A beginner with a pillow wins 2 to 12 of 100 rounds against seven practiced players" (learns (cup withBeginner))]⟩,
  ⟨12,"Teams",[``harvest,``teams,``tough,``extra],[
    .sample "The solids of the team round are valid" (harvest.level.issues == [] && harvest.issues toys == []),
    .sample "Two equal teams win 35 to 65 of 100 rounds, and one round of ten reaches the time limit at most" (35/100 ≤ even.1 && even.1 ≤ 65/100 && even.2 ≤ 40),
    .sample "Three toys with help win 25 to 60 of 100 rounds against four on both sides"
      (25/100 ≤ fewer.1 && fewer.1 ≤ 60/100 && 40/100 ≤ mirrored.1 && mirrored.1 ≤ 75/100),
    .conflict "Three toys need twice the wits, energy and strength. This is a lot. Filling the team with a computer player can be the better answer."]⟩,
  ⟨13,"Points of a match",[``points],[
    .sample "Half of the matches leave at most two players without a chance, each match has a winner, and a third of the winners did not lead after two rounds" (open_ points cupRows)]⟩,
  ⟨14,"Crowding on the leader",[``spiteful],[
    .sample "If players look for the leader in 15 of 100 decisions, the leader still wins 3 of 100 next rounds" (3/100 ≤ crowned (cup (spiteful 15))),
    .review "Watch how often people make a pact against the leader. The simulation only shows what a given amount of spite does."]⟩,
  ⟨15,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time" ((flow.clashes (measures (rounds field))).isEmpty)]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (arenas.map fun a => (a.level,a.starts,a.storm,a.gusts,a.drops),toys,points)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Picks a favorite toy and laughs at its body.",[
    .limit "Everybody can lift everybody, but only Moss can lift Moss" (.derived [``toys] "The heavy toy needs one clear advantage."),
    .limit "A kick moves Pip more than twice as far as Moss" (.derived [``toys] "Players must see the mass.")],["The library has no wobbly body. The fun of the movement needs a test in the engine."]⟩,
  ⟨2,"Knows each arena by one picture.",[
    .limit "The solids, starts, storms and weapons are valid" (.derived [``arenas] "A round needs an arena without holes in its data."),
    .limit "Each start is safe for four seconds" (.derived [``arenas] "Nobody may lose before the first input.")],[]⟩,
  ⟨3,"Fears the arena more with each second.",[
    .limit "The danger ends each round of eight peaceful toys" (.derived [``arenas] "Two players who avoid each other must not keep six others waiting."),
    .limit "A sleeping toy slides over the wet deck" (.derived [``ferry] "The roll of the ship must matter."),
    .limit "A train hits a toy that waits on a track, and nothing hits a toy between the tracks" (.derived [``yard] "The danger must have a safe place."),
    .limit "Ice makes a kick go twice as far" fit,
    .limit "The last wind is faster than each toy" (.derived [``roof,``toys] "The wind must end the round.")],[]⟩,
  ⟨4,"Says 'one more round'.",[.limit "Nine of ten rounds take 10 to 90 seconds, and none reaches the time limit" (.assumed "A short round forgives a loss.")],[]⟩,
  ⟨5,"Blames or praises a friend and not the game.",[.limit "Opponents cause at least 60 of 100 exits, and own mistakes at most 30" (.assumed "The players are the main danger.")],[]⟩,
  ⟨6,"Does not think about the start.",[
    .limit "Each start wins between a twentieth and a quarter of the rounds" (.assumed "The limits are half and twice of a fair share, rounded."),
    .limit "This also holds after a shift of all starts by one meter in the two narrow arenas" (.assumed "The same limits apply.")],[]⟩,
  ⟨7,"Takes the toy that looks best.",[.limit "No toy beats or loses to another one too often, in each arena and in all arenas" (.assumed "The choice may matter a little.")],[]⟩,
  ⟨8,"Runs for a weapon and is sometimes glad to have none.",[.limit "Each weapon helps, and none is worth more than twice as much as another one" fit],[]⟩,
  ⟨9,"Shakes a button as long as hope is left.",[
    .limit "A fifth of the sleeping toys wake up in the round, one winner of ten was knocked out, and nobody sleeps four times in a row" fit],[]⟩,
  ⟨10,"Watches the others and laughs.",[.limit "Half of the losers wait at most 30 seconds, and 95 of 100 at most 70 seconds" (.assumed "A longer wait invites players to leave.")],
    ["The first player who leaves the plateau can wait for a minute."]⟩,
  ⟨11,"Wins a round on the first evening.",[.limit "A beginner with a pillow wins 2 to 12 of 100 rounds against seven practiced players" (.assumed "One evening has about thirty rounds.")],[]⟩,
  ⟨12,"Calls to the team and shares a plan.",[
    .limit "The solids of the team round are valid" (.derived [``harvest] "The round needs valid data."),
    .limit "Two equal teams win 35 to 65 of 100 rounds, and one round of ten reaches the time limit at most" (.assumed "The two sides are mirror images."),
    .limit "Three toys with help win 25 to 60 of 100 rounds against four on both sides" fit],["The simulated toys have no plan as a team."]⟩,
  ⟨13,"Believes in a win before the last round.",[
    .limit "Half of the matches leave at most two players without a chance, each match has a winner, and a third of the winners did not lead after two rounds" fit],[]⟩,
  ⟨14,"Enjoys the crown and pays for it.",[
    .limit "If players look for the leader in 15 of 100 decisions, the leader still wins 3 of 100 next rounds" fit],[]⟩,
  ⟨15,"Breathes after each round.",[],flow.gaps ++ (flow.clashes (measures (rounds field))).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 15) rows
  -- The checks below play many rounds. Each one gets a draft that failed in place of many small changes.
  let dull := games [fenced] 40
  guardBriefSamples rows ``brief (tries := 200) (tools := [``seed]) (broken := [
    ("The danger ends each round of eight peaceful toys",ends [smallCircle]),
    ("A sleeping toy slides over the wet deck",slides {ferry with level := {ferry.level with solids := ferry.level.solids.map fun s => {s with grip := 0.6}}} 12),
    ("Nine of ten rounds take 10 to 90 seconds, and none reaches the time limit",lengthy dull),
    ("Opponents cause at least 60 of 100 exits, and own mistakes at most 30",fights (games [pond] 60 blind)),
    -- The beginner always has start 0.
    ("Each start wins between a twentieth and a quarter of the rounds",startsFair (games [plateau] 200 withBeginner)),
    ("This also holds after a shift of all starts by one meter in the two narrow arenas",startsFair (games [ferry] 200 withBeginner)),
    ("No toy beats or loses to another one too often, in each arena and in all arenas",toysFair (games arenas 60 firstToys)),
    ("Each weapon helps, and none is worth more than twice as much as another one",weaponsFair (games (arenas.map firstPin) 80)),
    ("A fifth of the sleeping toys wake up in the round, one winner of ten was knocked out, and nobody sleeps four times in a row",wakes (games (arenas.map longSleep) 40)),
    ("Half of the losers wait at most 30 seconds, and 95 of 100 at most 70 seconds",shortWaits dull),
    ("A beginner with a pillow wins 2 to 12 of 100 rounds against seven practiced players",learns (cup mixed)),
    ("Two equal teams win 35 to 65 of 100 rounds, and one round of ten reaches the time limit at most",35/100 ≤ (teamRounds 3 4 1 #[] 60).1),
    ("Three toys with help win 25 to 60 of 100 rounds against four on both sides",25/100 ≤ (teamRounds 3 4 1 #[] 60).1),
    ("Half of the matches leave at most two players without a chance, each match has a winner, and a third of the winners did not lead after two rounds",
      open_ firstPoints (cup mixed 60)),
    ("If players look for the leader in 15 of 100 decisions, the leader still wins 3 of 100 next rounds",3/100 ≤ crowned (cup (spiteful 100))),
    ("The simulation contradicts no time",(flow.clashes (measures (rounds dull))).isEmpty)])
  guardBriefMap rows (Brief.MapTopic.brawlParty ++ Brief.MapTopic.direction) [("Characters",[1]),("Solids",[2]),("Dangers",[3]),("Round length",[4]),("Ways to leave",[5]),
    ("Fair starts",[6]),("Fair characters",[7]),("Weapons",[8]),("Knockouts",[9]),("Waiting",[10]),("New players",[11]),("Teams",[12]),("Points of a match",[13]),
    ("Crowding on the leader",[14]),("Flow of play",[15])]
  guardBriefFlow aims 15 flow (measures (rounds field))
  guardBriefAims rows aims version (admitted := List.range' 1 15)
end GamelibTest.BolsterBash
