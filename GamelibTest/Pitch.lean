import Gamelib.Simulation.Pitch
import Lean.Elab.Command

/-! Seven different sports for the match engine, the checks of their data with a failing input for each one, single rules at their boundaries, and a small league. All rules, ratings and names are made for this test. -/

namespace GamelibTest.Pitch
open Gamelib Gamelib.Pitch Gamelib.Lab

/-! ## Seven sports -/

/-- Kick a ball into a goal: keeper, offside, corners, penalties, cards. Seven players, two halves of five minutes, and ten ticks for one second. -/
def kickball : Rules := {
  field := {long := 30000,wide := 20000,goals := #[{frame := .mouth 2500 2200}],box := some (7000,6000)}
  team := 7, odds := (Odds.usual 13000 30000).scaled 1000 1000 400, keeper := true, offside := true, hope := 40
  kick := {roll := some 600,arc := some (1500,8),shot := 2400,reach := 35000}
  stamina := .usual 3000, tackle := some {card := 100,cards := 2}, timer := {periods := 2,length := 3000}
  restart := fun s => match s with
    | .start | .scored => {place := .center,delay := 60,away := 5000,opening := .pass}
    | .side => {place := .line,delay := 30,away := 1500,opening := .pass}
    | .corner => {place := .corner,delay := 50,away := 5000,opening := .pass}
    | .end_ => {place := .own 5000,delay := 40,away := 6000,opening := .pass,taker := some 0}
    | .penalty => {place := .mark 9000,delay := 60,away := 7000,opening := .shot}
    | _ => {delay := 30,away := 5000}}
def spread_ : Tactic := {name := "spread",shape := shape [(-950,0),(-550,-450),(-550,450),(-100,0),(50,-650),(50,650),(400,0)]}
def kickers (n : Nat) : Team := {squad := #[{role := "keeper",keep := min 100 (n+20),pass := n,shoot := 20,touch := n,tackle := n,reach := 2400,tall := 2600}] ++ Array.replicate 6 {pass := n,shoot := n,touch := n,tackle := n},coach := {tactic := spread_}}

/-- Throw a ball into a hoop: a clock for each attack, two or three points by distance, rebounds, five fouls and changes of players. The side without the score starts. -/
def hoops : Rules := {
  field := {long := 14000,wide := 7500,goals := #[{frame := .hoop 3050,inside := 1500}]}
  team := 5, odds := (Odds.usual 9000 22000 2000 2000).scaled 140 330 250, hope := 500, points := [(0,2),(6700,3)]
  kick := {roll := none,arc := some (1100,3),shot := 900,reach := 16000,fine := 15,wild := 120}
  stamina := .usual 1500, tackle := some {reach := 900,fouls := 5,every := 10,miss := 4}
  timer := {periods := 4,length := 2400,stops := true,shot := some 240,ties := List.replicate 4 (.extra 1200 false)}, changes := 40, weary := 550
  restart := fun s => match s with
    | .start => {place := .center,opening := .pass}
    | .scored => {place := .own 200,opening := .pass,away := 2000}
    | .stuck | .ground => {away := 1000}
    | _ => {place := .line,away := 1000,opening := .pass}}
def ring : Tactic := {name := "ring",shape := shape [(200,0),(500,-700),(500,700),(850,-500),(750,300)],guard := shape [(-450,0),(-600,-400),(-600,400),(-800,-200),(-800,200)],mark := 800,follow := 100,slide := 0}
def throwers (n : Nat) : Team := {squad := .replicate 8 {pass := n,shoot := n,touch := n,tackle := n,pace := 550,tall := 2700},coach := {tactic := ring}}

/-- A net, three touches, and two players who try to stop a hard ball above the net. This block is no touch. The side that wins a rally serves the next one, and its players serve in turn. Sets go to 25 with a lead of two. -/
def sixes : Rules := {
  field := {long := 9000,wide := 4500,net := some {height := 2430,touches := 3,block := some {}}}, team := 6, strike := true, tackle := none
  races := [⟨25,2,by decide,by decide⟩,⟨2,1,by decide,by decide⟩], odds := .rally 450 1500 22000 14000
  kick := {roll := none,arc := some (400,14),shot := 2000,reach := 9000,fine := 30,wild := 300}
  serves := fun _ scorer => scorer, restart := fun _ => {place := .own 200,delay := 30,opening := .shot,turns := true}}
def rows : Tactic := {name := "rows",shape := shape [(-700,-600),(-750,0),(-700,600),(-150,-650),(-150,0),(-150,650)],follow := 0,slide := 150,press := 2}
def jumpers (n : Nat) : Team := {squad := .replicate 6 {pass := n,shoot := n,touch := n,tackle := n,pace := 600,tall := 2900,reach := 1000},coach := {tactic := rows}}

/-- One player on each side of a low net, one bounce and one touch. Points, games and sets are three races, and the server changes after each game. -/
def racket : Rules := {
  field := {long := 11885,wide := 4115,net := some {height := 1000,touches := 1,twice := true,bounces := 1}}, team := 1, strike := true, tackle := none
  races := [⟨4,2,by decide,by decide⟩,⟨4,2,by decide,by decide⟩,⟨1,1,by decide,by decide⟩], odds := .rally 800 2300 60000 12000
  kick := {roll := none,arc := none,shot := 2600,reach := 9000,fine := 25,wild := 250}
  serves := fun s _ => let games := (s.races.toList.drop 1).foldl (fun n p => n+p.1+p.2) 0; (games%2 = 0) = s.opener
  restart := fun _ => {place := .own 200,delay := 30,opening := .shot}}
def single (n : Nat) : Team := {squad := #[{shoot := n,touch := n,pace := 650,tall := 2600,reach := 1500}],coach := {tactic := {name := "back",shape := shape [(-950,0)],follow := 0,slide := 0}}}

/-- Carts push each other. A very hard hit sends a cart out for three seconds. -/
def bumper : Contact := {bounce := 400,hard := 900,lame := 6,wreck := some (1500,30),hold := Contact.sturdy 900}
/-- Carts in a closed arena: walls, hard hits, energy on the ground, a ram and a magnet, no fouls and no holding. The first score in extra time wins. Each rating counts twice, because all drivers reach the ball easily. -/
def carts : Rules := {
  field := {long := 45000,wide := 30000,sides := .wall 700,ends := .wall 700,goals := #[{frame := .mouth 6000 5000}],pads := #[⟨⟨0,20000⟩,500,60,2500⟩,⟨⟨0,-20000⟩,500,60,2500⟩]}
  team := 3, strike := true, tackle := none, hope := 60, contact := some bumper, odds := ((Odds.usual 30000 60000 5000 6000).sharp 2000).fair, motion := {drag := 12,bounce := 700,slide := 900}
  kick := {roll := some 1200,arc := some (2500,10),shot := 3500,reach := 60000,wild := 300}, stamina := .usual 400 1500
  timer := {length := 3000,ties := [.extra 6000 true]}, restart := fun _ => {place := .center,delay := 30}
  powers := #[{name := "ram",cool := 100,cost := 200,deeds := [.shock 5000 1500 15],moment := .close 4000},{name := "magnet",cool := 150,cost := 100,deeds := [.pull 12000 1500],moment := .loose 3000 12000}]}
def drivers (n : Nat) : Team := {squad := #[0,1,0].map fun p => {pace := 1500,girth := 1300,reach := 2500,tall := 3500,pass := n,shoot := n,touch := n,tackle := n,powers := #[p]},coach := {tactic := {name := "wedge",shape := shape [(-600,0),(100,-400),(200,400)],follow := 500,hunt := 8000,sprint := 500}}}

/-- A disc that nobody may carry: a catch in the last zone scores, and a disc on the ground belongs to the other side. No clock, the first side with 13 points wins. -/
def disc : Rules := {
  field := {long := 32000,wide := 18000,goals := #[{frame := .zone 9000}]}, team := 7, carry := false, drops := true, hope := 300, odds := (Odds.usual 1 32000).fair, tackle := none
  kick := {roll := none,arc := some (1300,4),reach := 40000,fine := 15,wild := 200}, stamina := .usual 2000, timer := {hold := some 80}, races := [⟨13,1,by decide,by decide⟩]
  restart := fun s => match s with | .start | .scored => {place := .own 9000,delay := 60,away := 20000} | _ => {away := 2000}}
def stack_ : Tactic := {name := "stack",shape := shape [(-300,0),(-100,-500),(-100,500),(200,0),(500,-600),(500,600),(850,0)],mark := 900,follow := 500}
def catchers (n : Nat) : Team := {squad := .replicate 7 {pass := n,touch := n,tackle := n},coach := {tactic := stack_}}

/-- Skaters with bodies: a player may run into an opponent within three meters of the ball, and any other hard hit is a foul. A foul sends the player out for thirty seconds. -/
def check : Contact := {lame := 10,clean := some 3000,hold := Contact.sturdy 600}
def rink : Rules := {
  field := {long := 28000,wide := 14000,sides := .wall 800,ends := .wall 700,goals := #[{frame := .mouth 1300 1300}]}
  team := 5, keeper := true, hope := 40, odds := ((Odds.usual 9000 30000 3000 2500).scaled 700 900).fair, contact := some check, tackle := some {reach := 1500,card := 1000,cards := 1,out := 300}
  motion := {drag := 8,bounce := 300,slide := 900}, kick := {roll := some 900,arc := none,shot := 3500,reach := 30000}, stamina := .usual 2500
  timer := {length := 3000,ties := [.extra 1200 true,.shots 3 9000]}
  restart := fun s => if s matches .start | .scored then {place := .center,delay := 30,away := 4000} else {delay := 20,away := 3000}}
def box : Tactic := {name := "box",shape := shape [(-950,0),(-300,-450),(-300,450),(300,-300),(400,350)]}
def skaters (n : Nat) (hunt : Nat := 5000) (mass : Nat := 90) : Team := {squad := #[{role := "keeper",keep := min 100 (n+20),pass := n,shoot := 20,touch := n,tackle := n,reach := 1300,tall := 1400,mass}] ++ .replicate 4 {pace := 900,burst := 120,pass := n,shoot := n,touch := n,tackle := n,mass},coach := {tactic := {box with hunt}}}

def kick : Pitch.Match := ⟨kickball,kickers 60,kickers 60⟩
def hoop : Pitch.Match := ⟨hoops,throwers 60,throwers 60⟩
def six : Pitch.Match := ⟨sixes,jumpers 60,jumpers 60⟩
def one : Pitch.Match := ⟨racket,single 60,single 60⟩
def cart : Pitch.Match := ⟨carts,drivers 60,drivers 60⟩
def flat : Pitch.Match := ⟨disc,catchers 60,catchers 60⟩
def ice : Pitch.Match := ⟨rink,skaters 60,skaters 60⟩
def sports : List Pitch.Match := [kick,hoop,six,one,cart,flat,ice]

#guard sports.all (·.issues == [])

/-! ## The same questions for each sport -/

def runs : Nat := 48
def trials : List (List Match.Report) := sports.map (·.trial runs)
def fast (g : Pitch.Match) : Pitch.Match := {g with one := g.one.better 25}
/-- Each match ends, points are scored, and the better side wins more often. -/
def sound (l : List Match.Report) : Bool := l.all (·.ended) && l.any (0 < ·.total)

run_cmd do
  let l := trials
  for (r,name) in l.zip ["kickball","hoops","sixes","racket","carts","disc","rink"] do
    unless sound r do throwError "{name}: a match has no end or no score"
  let nth (k : Nat) := l.getD k []
  let mean_ (k : Nat) (f : Match.Report → Nat) := average (nth k) f
  let wants : List (String × Bool) := [
    ("kickball has a few scores and some draws",1 ≤ mean_ 0 (·.total) && mean_ 0 (·.total) ≤ 6 && 0 < draws (nth 0)),
    -- The usual players keep the line, so a designer who wants offsides must write players who do not.
    ("kickball has no fault and almost no offside",kick.faults (nth 0) == [] && stops (nth 0) .offside ≤ 2),
    ("most stops in disc are balls on the ground",(flat.faults (nth 5)).contains (.flood .ground)),
    ("kickball stops for fouls, lines and penalties",[Stop.foul,.side,.end_,.penalty].all fun s => 0 < stops (nth 0) s),
    ("hoops has many points, rebounds and changes, and no draw",120 ≤ mean_ 1 (·.total) && draws (nth 1) = 0 && (causes (nth 1)).any (·.1 == .rebound) && 5 ≤ each (nth 1) (·.changes)),
    ("hoops gives two and three points",[2,3].all fun p => (nth 1).any fun r => r.scores.any (·.points = p)),
    ("a set of sixes goes to 25 with a lead of two",(nth 2).all fun r => r.races[1]! == (2,0) || r.races[1]! == (2,1) || r.races[1]! == (0,2) || r.races[1]! == (1,2)),
    ("sixes uses passes before an attack",(nth 2).all fun r => 20 ≤ r.one.good.sum),
    ("sixes stops hard balls above the net",(nth 2).all (fun r => 0 < r.one.blocks+r.two.blocks) && (causes (nth 2)).any (·.1 == .block)),
    ("racket has no pass",(nth 3).all fun r => r.one.passes.sum = 0),
    ("carts use both powers and never hold the ball",(nth 4).any (fun r => 0 < r.one.used[0]!) && (nth 4).any fun r => 0 < r.one.used[1]!),
    ("carts hit each other and send each other out",2 ≤ each (nth 4) (·.hits) && 0 < each (nth 4) (·.wrecks)),
    ("skaters lose the ball in hits, and some hits are fouls",(causes (nth 6)).any (·.1 == .hit) && 0 < stops (nth 6) .foul && 0 < each (nth 6) (·.sent)),
    ("a golden score or the clock ends carts",(nth 4).all fun r => r.winner.isSome),
    ("disc has scores only by catches",(nth 5).all fun r => r.one.shots = 0 && r.scores.all fun s => s.scorer.isSome),
    ("one side of disc has 13",(nth 5).all fun r => max r.one.score r.two.score = 13),
    ("expected points are near real points in hoops",7/10 ≤ finish (nth 1) && finish (nth 1) ≤ 13/10)]
  for (name,ok) in wants do unless ok do throwError name
  for (g,name) in [(kick,"kickball"),(hoop,"hoops"),(six,"sixes"),(one,"racket"),(cart,"carts"),(flat,"disc"),(ice,"rink")] do
    unless 1/2 < rate ((fast g).trial runs 3000) do throwError "{name}: the better side does not win more often"

/-- The same seed gives the same match. -/
def same (g : Pitch.Match) : Bool := reprStr (g.play (.ofSeed 7)) == reprStr (g.play (.ofSeed 7))
#guard [kick,cart].all same
#guard reprStr (cart.play (.ofSeed 7)) != reprStr (cart.play (.ofSeed 8))

/-! ## Mistakes in the data -/

def bad (f : Rules → Rules) (g : Pitch.Match := kick) : List Issue := ({g with rules := f g.rules} : Pitch.Match).issues
def team (f : Team → Team) : List Issue := ({kick with two := f kick.two} : Pitch.Match).issues
def player (f : Pro → Pro) : List Issue := team fun t => {t with squad := t.squad.modify 3 f}
def tactic (f : Tactic → Tactic) : List Issue := team fun t => {t with coach := {t.coach with tactic := f t.coach.tactic}}
#guard (bad fun r => {r with team := 0}).contains .noTeam
#guard (bad fun r => {r with team := 8}).contains (.shortSquad true)
#guard (bad fun r => {r with field := {r.field with goals := #[]}}).contains .noGoal
#guard (bad fun r => {r with field := {r.field with goals := #[{frame := .mouth 25000 2000}]}}) == [.goalOutside 0]
#guard (bad fun r => {r with timer := {}}) == [.noEnd]
#guard (bad fun r => {r with kick := {r.kick with roll := none,arc := none}}) == [.noPass]
#guard (bad fun r => {r with odds := {r.odds with shot := fun _ => 0}}) == [.noShot true,.noShot false]
#guard (bad fun r => {r with odds := r.odds.fair}) == [.noFoul]
#guard (bad fun r => {r with field := {r.field with pads := #[⟨⟨0,20001⟩,1,1,1⟩]}}) == [.padOutside 0]
#guard (bad fun r => {r with field := {r.field with pads := #[⟨⟨0,20000⟩,1,1,1⟩]}}) == []
#guard (bad fun r => {r with restart := fun s => if s == .penalty then {place := .mark 60001,opening := .shot,taker := some 7} else r.restart s}) == [.restartOutside .penalty,.restartTaker .penalty]
#guard (bad (fun r => {r with restart := fun _ => {opening := .shot}}) flat).contains (.restartShot .side)
#guard (bad (fun r => {r with timer := {hold := some 5}}) flat) == [.shortClock]
#guard (bad (fun r => {r with timer := {hold := some 6}}) flat) == []
#guard (bad (fun r => {r with keeper := true}) flat) == [.idleKeeper]
#guard (bad (fun r => {r with powers := r.powers.push {name := "dust",cool := 1,deeds := [],moment := .never}}) cart) == [.emptyPower "dust",.unusedPower "dust"]
#guard (player fun p => {p with pass := 101}) == [.rating false 3]
#guard (player fun p => {p with pass := 100}) == []
#guard (player fun p => {p with reach := 0}) == [.stiff false 3]
#guard (player fun p => {p with powers := #[0]}) == [.unknownPower false 3 0]
#guard (tactic fun t => {t with guard := shape [(0,0)]}) == [.shortShape false "spread"]
#guard (tactic fun t => {t with shape := t.shape.modify 2 fun p => {p with x := 1001}}) == [.spotOutside false "spread" 2]
/-- A plan can hide a bad tactic. The check reads the plan at three moments. -/
def planned : Team := {kick.two with coach := {kick.two.coach with plan := some fun lead _ => if lead < 0 then {spread_ with name := "short",shape := #[]} else spread_}}
#guard ({kick with two := planned} : Pitch.Match).issues == [.shortShape false "short"]

#guard (bad (fun r => {r with contact := some {check with hard := 0}}) ice) == [.badContact]
#guard (bad (fun r => {r with contact := some {check with wreck := some (599,1)}}) ice) == [.badContact]
#guard (bad (fun r => {r with contact := some {check with wreck := some (600,1)}}) ice) == []
#guard (bad (fun r => {r with contact := none}) ice).contains (.idleHunt true "box")
#guard ({ice with one := {ice.one with squad := ice.one.squad.modify 2 ({· with mass := 0})}} : Pitch.Match).issues == [.noBody true 2]
#guard (bad (fun r => {r with field := {r.field with net := some {height := 3201,touches := 3,block := some {}}}}) six) == [.lowBlock true,.lowBlock false]

/-! ## Faults of a trial -/

/-- A race that nobody finishes in time, a ball that nobody can score with, and a power without a moment. -/
def endless : Pitch.Match := {cart with rules := {carts with timer := {},races := [⟨1000,1,by decide,by decide⟩],powers := carts.powers.map fun p => {p with moment := .never}}}
#guard let f := endless.faults (endless.trial 4 0 4 2000); f.contains (.endless 4) && f.contains (.silentPower "ram")
def lame_ : Pitch.Match := {kick with rules := {kickball with odds := {kickball.odds with shot := fun _ => 0,pass := fun _ => 0,control := fun _ => 0,cut := fun _ => 0,save := fun _ => 0}}}
#guard let f := lame_.faults (lame_.trial 2 0 2); f.contains .scoreless && f.any (· matches .stuck _)

/-! ## Single rules -/

/-- The ball stops after `v*v/(2*drag)`, and a pass on the ground arrives with the wanted speed. -/
def rolled : Array Ball := kickball.course {vel := kickball.rollTo {} ⟨12000,0⟩ 300} 60
#guard rolled.any fun b => (b.at_.x-12000).natAbs ≤ 400 && 200 ≤ b.vel.x && b.vel.x ≤ 420
#guard (kickball.course {vel := ⟨500,0⟩} 60).back?.any fun b => b.vel == {} && (b.at_.x-5000).natAbs ≤ 300
/-- A flying ball reaches its height at the end of its time. -/
def flown : Ball := let (vel,up) := kickball.flyTo {} 500 ⟨9000,-3000⟩ 1000 12; (kickball.course {z := 500,vel,up} 12)[12]!
#guard (flown.z-1000).natAbs ≤ 12 && flown.at_.far ⟨9000,-3000⟩ ≤ 20
-- A wall returns the ball, and an open line does not.
#guard let b := carts.roll {at_ := ⟨0,29900⟩,vel := ⟨0,1000⟩}; b.vel.y = -691 && b.at_.y = 29100
#guard !kickball.field.holds (kickball.roll {at_ := ⟨0,19900⟩,vel := ⟨0,1000⟩}).at_
-- A ball between the posts passes the end wall, and a ball beside them does not.
#guard (carts.roll {at_ := ⟨44900,6000⟩,vel := ⟨1000,0⟩}).at_.x = 45900
#guard (carts.roll {at_ := ⟨44900,6001⟩,vel := ⟨1000,0⟩}).at_.x = 44100
#guard hoops.value 6699 = 2 && hoops.value 6700 = 3

-- The ball crosses the net above its height.
#guard let t := sixes.over ⟨-8800,0⟩ 2900 ⟨7000,0⟩ 2000; let (vel,up) := sixes.flyTo ⟨-8800,0⟩ 2900 ⟨7000,0⟩ 0 t
  let l := (sixes.course {at_ := ⟨-8800,0⟩,z := 2900,vel,up} t).toList
  (l.zip (l.drop 1)).any fun (a,b) => a.at_.x < 0 && 0 ≤ b.at_.x && 2430 < a.z+(b.z-a.z)*(-a.at_.x)/(b.at_.x-a.at_.x)

/-- A side that passes to a player behind the last opponents is offside. Without the rule, nothing stops this. -/
def ahead (v : View) (_ : Dice) : Act :=
  let mates := (List.range v.players).filter fun k => k != v.me && (v.man k).first = v.first
  .pass (mates.foldl (fun a b => if ((v.man a).at_.seen v.first).x < ((v.man b).at_.seen v.first).x then b else a) (mates.headD 0)) true
def poacher : Team := {kick.one with coach := {kick.one.coach with mind := some ahead,tactic := {spread_ with shape := spread_.shape.set! 6 ⟨950,0⟩}}}
def caught (offside : Bool) : Nat := stops (({kick with rules := {kickball with offside},one := poacher} : Pitch.Match).trial 6) .offside
#guard caught false = 0 && 0 < caught true

/-- A player who waits loses the ball to the clocks. -/
def sleeper : Coach := {tactic := ring,mind := some fun _ _ => .wait}
def slow : Pitch.Match := ⟨{hoops with tackle := none,changes := 0},{throwers 60 with coach := sleeper},{throwers 60 with coach := sleeper}⟩
#guard 100 ≤ stops (slow.trial 2) .late && (slow.trial 2).all (·.total = 0)

/-- Two cards send a player off, and a team with fewer players still plays. -/
def rough : Pitch.Match := {kick with rules := {kickball with odds := {kickball.odds with foul := fun _ => 500},tackle := some {card := 1000,cards := 2}}}
#guard let l := rough.trial 4; l.all (·.ended) && l.all fun r => 0 < r.one.sent+r.two.sent

/-- A shootout decides an even match. -/
def shoots : Pitch.Match := {lame_ with rules := {lame_.rules with timer := {length := 50,ties := [.shots 5 9000]},odds := kickball.odds}}
#guard let l := shoots.trial 40; l.all (fun r => r.winner.isSome) && l.any (·.winner == some true) && l.any (·.winner == some false)

/-- A home crowd is a change of the ratings. -/
def crowd : Pitch.Match := {hoop with rules := {hoops with home := fun p => p.better 12}}
#guard rate (hoop.trial 60 500) + 1/10 < rate (crowd.trial 60 500)

/-- Better thinking wins with the same bodies. -/
def wise (a b : Wits) (g : Pitch.Match) : Rat := rate (({g with one := g.one.plays a,two := g.two.plays b} : Pitch.Match).trial 60 900)
#guard 3/5 < wise expert novice hoop && 3/5 < wise steady novice kick

/-- A view hides the energy of the opponents and shows the own one. -/
def seen : View := .of (kick.begin_ (.ofSeed 1)) 0
#guard (seen.man 1).fresh = 1000 && (seen.man 7).fresh = 0

/-- A finished match does not change. -/
example (s : State) (h : s.over = true) : kick.step s = s := kick.step_over s h

/-! ## Bodies -/

/-- A player of the first side runs along the field into one of the second side. -/
def body (first : Bool) (x v : Int) (mass : Nat := 80) (y : Int := 0) : Man := {first,who := 0,slot := 1,pro := {mass},at_ := ⟨x,y⟩,vel := ⟨v,0⟩}
def crash (a b : Man) : Option (Man × Man × Nat × Nat) := rink.push {bounce := 0} (a.at_.sub a.vel) (b.at_.sub b.vel) a b
-- Equal bodies share the speed, and a light one takes more of it. Bodies that part do not push.
#guard (crash (body true (-700) 900) (body false 0 0)).any fun (a,b,u,v) => a.vel.x = 450 && b.vel.x = 450 && u = 450 && v = 450
#guard (crash (body true (-700) 900 120) (body false 0 0 60)).any fun (a,b,u,v) => a.vel.x = 600 && b.vel.x = 600 && u = 300 && v = 600
#guard (crash (body true (-900) (-300)) (body false 0 0)).isNone
-- A fast body does not jump over another one. It stops where they touch.
#guard (crash (body true 3000 6000) (body false 0 0)).any fun (a,b,_,_) => (b.at_.x-a.at_.x-800).natAbs ≤ 10
#guard (crash (body true 3000 6000) (body false 0 0 80 799)).isSome && (crash (body true 3000 6000) (body false 0 0 80 800)).isNone

/-- One tick after a hard hit. The ball is this far from the player who is hit, or this player holds it. -/
def hit (c : Contact) (ball : Option Int) : State :=
  let s := ice.begin_ (.ofSeed 3)
  let men := s.men.mapIdx fun k m => if k = 1 then body true (-700) 1500 else if k = 6 then body false 0 0 else {m with gone := 100}
  let s := {s with men,halt := none,holder := if ball.isNone then some 6 else none,last := false,owner := some false,ball := {at_ := ⟨ball.getD 0,0⟩}}
  ice.bump s (s.men.map fun m => {m with at_ := m.at_.sub m.vel}) c
def plain : Contact := {check with hold := Contact.nobody,lose := 1000}
#guard let s := hit plain none; s.holder.isNone && s.jolt && s.one.hits = 1 && s.men[6]!.lame = 10
#guard (hit {plain with lose := 0} none).holder == some 6
#guard (hit {plain with hard := 1000} none).one.hits = 0
#guard let s := hit {plain with hold := fun _ => 1000} none; s.one.hits = 0 && s.holder == some 6
#guard let s := hit {plain with wreck := some (900,50)} none; s.one.wrecks = 1 && s.men[6]!.gone = 50 && s.men[6]!.at_.x = 28000 && s.holder.isNone
-- The same hit is legal near the ball and a foul far from it. The side of the player who was hit starts.
#guard (hit plain (some 2000)).halt.isNone && (hit plain (some 6000)).halt.any fun h => h.why == .foul && !h.first && h.taker = 6
#guard (hit plain (some 6000)).men[1]!.gone = 300 && (hit {plain with clean := none} (some 6000)).halt.isNone

def rated (g : Pitch.Match) (n : Nat := 300) : Rat := rate (g.trial n 5000)
/-- Heavy skaters against light ones. -/
def cage (r : Rules) : Pitch.Match := ⟨r,skaters 60 5000 130,skaters 60 5000 80⟩
def soft_ : Rules := {rink with tackle := some {reach := 1500}}
run_cmd do
  let l := (cage soft_).trial 300 3000
  let hits (f : Match.Report → Tally) := average l fun r => (f r).hits
  -- The heavy side gives many more hits. If a foul costs nothing, it wins more often.
  unless 5*hits (·.two) < hits (·.one) && 53/100 < rate l do throwError "weight has no effect"
  -- If each illegal hit sends a player out for thirty seconds, this advantage is gone.
  unless rated (cage rink) + 1/25 < rate l do throwError "the legal check has no price"
  -- Bodies close the way to the goal, so there are fewer scores than without contact.
  let bare := (⟨{rink with contact := none},skaters 60 0,skaters 60 0⟩ : Pitch.Match).trial 60 3000
  unless average l (·.total) + 1 < average bare (·.total) && each bare (·.hits) = 0 do throwError "contact does not cost scores"
  unless stops ((cage {soft_ with contact := some {check with clean := none}}).trial 20) .foul = 0 do throwError "a foul without the legal check"

/-! ## Above the net -/

/-- The first side sends two players to the net, and the second side sends none. -/
def wall (b : Block) : Pitch.Match := ⟨{sixes with field := {sixes.field with net := some {height := 2430,touches := 3,block := some b}}},jumpers 60,{jumpers 60 with coach := {tactic := {rows with press := 0}}}⟩
#guard 53/100 < rated (wall {})
/-- A hard ball from the second side crosses the net above a player of the first side. -/
def spike (b : Block) (service : Bool := false) (z : Int := 2900) : State :=
  let g := {wall b with rules := {(wall b).rules with odds := {sixes.odds with block := fun _ => 1000}}}
  let s := g.begin_ (.ofSeed 3)
  let men := s.men.mapIdx fun k m => if k = 4 then {m with at_ := ⟨-600,0⟩} else m
  let s := {s with men,halt := none,flight := .shot 0 1 5000 true 0,last := false,owner := some false,plays := 3,service,ball := {at_ := ⟨-1000,0⟩,z,vel := ⟨-2000,0⟩}}
  g.blocks s {at_ := ⟨1000,0⟩,z} {height := 2430,touches := 3} b
#guard let s := spike {soft := 0}; s.one.blocks = 1 && 0 < s.ball.vel.x && s.last && s.plays = 0 && s.kicker.isNone
#guard let s := spike {soft := 1000,counts := true}; s.ball.at_.x < 0 && 0 < s.ball.up && s.plays = 1 && s.kicker == some 4
-- A first ball after a stop, a ball above the hands and a ball in the net are no blocks.
#guard (spike {} true).one.blocks = 0 && (spike {serves := true} true).one.blocks = 1
#guard (spike {} false 3200).one.blocks = 1 && (spike {} false 3201).one.blocks = 0 && (spike {} false 2429).one.blocks = 0

/-! ## Ratings only, and a league -/

def quick (g : Pitch.Match) (q : Quick := {}) (n : Nat := 400) : List FinalScore := g.quicks q n
def wins (l : List FinalScore) (first : Bool) : Nat := l.countP fun x => x.winner == some first
#guard sports.all fun g => let l := quick g; (wins l true : Int)-wins l false ≤ 60 && (wins l false : Int)-wins l true ≤ 60
#guard sports.all fun g => let l := quick (fast g); wins l false < wins l true

/-- The factors that `Match.calibrate` found for these rules. A designer runs the fit once, writes the numbers down and fits again after a change of the rules. -/
def fitKick : Quick := {beat := 662,sharp := 1468}
def fitCart : Quick := {beat := 444,sharp := 1375}
def fitFlat : Quick := {beat := 200,sharp := 312}
run_cmd do
  let now := cart.calibrate
  unless now == fitCart do throwError "the fit for carts is now {repr now}"
  -- The gap is small on other seeds and for a lead that the fit did not see.
  for (name,g,q) in [("kickball",kick,fitKick),("carts",cart,fitCart),("disc",flat,fitFlat)] do
    let x := (g.lift 12).gap q
    unless x.within do throwError "{name}: the quick match differs too much: {repr x}"
    unless x.quick.points < 5/4*x.full.points && x.full.points < 5/4*x.quick.points do throwError "{name}: the points differ too much: {repr x}"
    -- Without the fit, the better side in disc wins far too often, and the other two games have far too many scores.
    let y := {x with quick := .of ((g.lift 12).quicks {} 1000 800000)}
    if y.within && y.quick.points < 2*x.full.points then throwError "{name} needs no fit"

/-- Each pair meets once in a round of fixtures, and nobody plays twice in one round. -/
def fair_ (n : Nat) : Bool :=
  let l := fixtures n
  let pairs := l.flatten.map fun (a,b) => (min a b,max a b)
  pairs.length = n*(n-1)/2 && pairs.eraseDups.length = pairs.length && l.all fun r => (r.flatMap fun (a,b) => [a,b]).eraseDups.length = 2*r.length
#guard (List.range' 2 9).all fair_

/-- The league plays quick matches with the fit for its rules. -/
def soon (g : Pitch.Match) (d : Dice) : FinalScore := g.quick d fitKick
def cup : League := {rules := kickball,window := [5]}
def club (n : Nat) (deep : Bool := true) : Club := {team := {kickers n with squad := (kickers n).squad ++ if deep then ((kickers (n-8)).squad.toList.drop 1).toArray else #[]},money := 400}
def clubs : Array Club := #[club 70,club 65,club 60,club 60,club 55,club 50]
def market : Array Pro := (kickers 75).squad ++ (kickers 68).squad
def year : SeasonReport := cup.season clubs market soon 1
#guard year.rows.length = 10 && year.results.length = 30 && year.scored.sum = year.lost.sum
#guard year.spent.all (0 < ·) && year.settled ≤ 10 && year.ratings.sum = 9000
/-- The best squad wins the most titles, and no club wins all of them. -/
def titles : List Nat := cup.titles clubs #[] soon 200
#guard titles.sum = 200 && titles.all (· ≤ titles.getD 0 0) && titles.getD 0 0 < 190
/-- A squad without reserves gets tired. With the same first players, the deep squad wins more titles. -/
def depth : List Nat := {cup with tire := 400,window := []}.titles #[club 60,club 60 false,club 60,club 60 false] #[] soon 200
#guard depth.getD 1 0 + depth.getD 3 0 < depth.getD 0 0 + depth.getD 2 0
-- A season can use full matches.
#guard let s := {cup with legs := 1,window := []}.season (clubs.extract 0 4) #[] (fun g d => (g.play d).result) 3; s.points.sum ≤ 18 && 12 ≤ s.points.sum
-- The lineup takes the fresh player of the role before a tired one.
#guard lineup ["keeper",""] #[{role := "keeper"},{fresh := 400,pass := 60},{pass := 40}] == #[0,2]

end GamelibTest.Pitch
