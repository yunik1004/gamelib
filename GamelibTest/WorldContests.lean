import Gamelib.World.Rules.ContestMind
import Gamelib.World.Rules.ContestJudge
import Gamelib.World.Rules.ContestTables
import Gamelib.World.Rules.ContestBall
import Gamelib.World.Rules.ContestWatch
import Gamelib.World.Rules.ContestCue
import Gamelib.World.Rules.ContestSeason
import Gamelib.World.Rules.ContestGround
import Gamelib.World.Rules.ContestCheck
import Gamelib.World.Rules.Walk
import Gamelib.Verification.Balance.Strong.Score
import Gamelib.World.Rules.Fluid
import Gamelib.World.Rules.Strike
import Gamelib.World.Rules.Ride
import Gamelib.World.Rules.Trade

/-! Balls, judges, computer players and seasons, each rule alone and then all beside the first rules of the world on a ship. Each `#guard` is one trace of a world. Only the theorems hold for all
inputs that they name. -/

open Gamelib Gamelib.World Gamelib.World.Rules.Contest
open Gamelib.World.Rules (walk fluid strikes ride trade)
open Blockout (Vec)

private def person (name side : String) (at_ : Vec) (stats : List (String × Float) := []) (mind : String := "") : Thing where
  name
  side
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_ := at_ + ⟨0,0,1.1⟩}
  stats := [("walk",6),("jump",5),("watched",1)] ++ stats
  facts := if mind == "" then [] else [("mind",mind)]
  meters := [("health",⟨100,100,0⟩)]
private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,kind := name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨900,900,1⟩
private def ball (at_ : Vec) (v : Vec := {}) (spin : Vec := {}) : Thing where
  name := "ball"
  mass := 0.43
  frame := {at_}
  velocity := v
  spin
  parts := #[{shape := .ball 0.11,bounce := 0.7}]
  stats := [("ball",1),("drag",0.25),("lift:spin",0.5),("roll",0.04)]
private def air (flow : Vec := {}) : Area := {name := "air",kind := "air",at_ := ⟨0,0,50⟩,size := ⟨900,900,120⟩,density := 1.2,flow}
private def zone (kind : String) (at_ size : Vec) : Area := {name := kind,kind,at_,size}
private def o (who : Id) (verb : String) (aim : Vec := {}) (amount : Float := 1) (target : Option Id := none) (what : String := "") : Order := {who,verb,aim,amount,target,what}
private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick - 1e-9).toArray.map fun (_,o) => .order o
/-- Orders that go on from one time to another. -/
private def span (l : List (Float × Float × Order)) : Rule Unit := .of "span" fun w => (l.filter fun (a,b,_) => a ≤ w.time && w.time < b).toArray.map fun (_,_,o) => .order o
private def at_ (w : World) (name : String) : Vec := (((w.find? name).bind w.thing?).map (·.at_)).getD {}
private def goods (w : World) (name good : String) : Nat := (((w.find? name).bind w.thing?).map (·.count good)).getD 0
private def fact (w : World) (name key : String) : String := ((((w.find? name).bind w.thing?).bind (·.fact? key))).getD ""
private def count (l : Array (Float × Event)) (kind : String) (what : String := "") : Nat := l.countP fun (_,e) => e.kind == kind && (what == "" || e.what == what)

/-! ## Flight -/

private def shot (spin flow : Vec) (ticks : Nat := 60) : Vec := at_ (run flight {things := #[floor,ball ⟨0,0,1⟩ ⟨20,0,12⟩ spin],areas := #[air flow]} ticks) "ball"
-- Drag shortens the way, a side spin bends it, a back spin lifts it, and wind carries it. Without an air area nothing of this happens.
#guard let free := at_ (run flight {things := #[floor,ball ⟨0,0,1⟩ ⟨20,0,12⟩ ⟨0,0,60⟩]} 60) "ball"; (free.x - 30).abs < 0.1 && free.y.abs < 0.01 && (shot {} {}).x < 28
#guard 1 < (shot ⟨0,0,60⟩ {}).y && (shot ⟨0,0,-60⟩ {}).y < -1 && (shot {} {}).y.abs < 0.01
#guard (shot {} {}).z + 0.5 < (shot ⟨0,-60,0⟩ {}).z && 1 < (shot {} ⟨0,15,0⟩).y
-- The forecast of a player and the laws agree in the air, and nearly after a bounce.
#guard let b := (ball ⟨0,0,1⟩ ⟨20,0,12⟩ ⟨0,0,60⟩).ready; let w : World := {things := #[floor.ready,b],areas := #[air]}; let f := forecast w b (.of b) 4
  ((f[80]!).at_ - shot ⟨0,0,60⟩ {} 80).length < 0.01 && ((f[120]!).at_ - shot ⟨0,0,60⟩ {} 120).length < 1.5
#guard let b := (ball ⟨0,0,1⟩).ready; let w : World := {things := #[b],areas := #[air]}; (reachTo w b ⟨0,0,1⟩ ⟨30,5,0.5⟩ 1.5).2 < 0.05
-- A ball rolls to a stop on flat ground, and goes on down a slope.
#guard let far (roll : Float) := (at_ (run flight {things := #[floor,{ball ⟨0,0,0.11⟩ ⟨5,0,0⟩ with stats := [("ball",1),("roll",roll)]}],areas := #[air]} 400) "ball").x;
  far 0.1 < 20 && 2*far 0.1 < far 0

/-! ## Strokes, hands and the dribble -/

private def kick : Tool := {verb := "kick",fast := 30,high := 1,best := 0.2,error := 0}
private def toss : Tool := {verb := "throw",held := true,fast := 20,high := 2.4,best := 1.8,error := 0}
private def pair (x : Float := 0.7) : World := {things := #[person "a" "x" {},floor,ball ⟨x,0,0.11⟩,person "b" "y" ⟨20,0,0⟩],areas := #[air]}
private def play (l : List (Float × Order)) (w : World := pair) (n : Nat := 100) := record (flight ++ shots [kick,toss] ++ hands [{},{verb := "grab",steal := 1}] ++ walk ++ script l) w n
-- A kick with half of the power is slower. A ball that is too far away is missed, and nobody who must not act can strike.
#guard let v (p : Float) := (at_ (play [(0.1,o 0 "kick" ⟨1,0,0.3⟩ p)] pair 40).1 "ball").x; 15 < v 1 && v 0.5 < v 1 - 5
#guard let (w,l) := play [(0.1,o 0 "kick" ⟨1,0,0⟩)] (pair 3); count l "missed" == 1 && (at_ w "ball").x == 3
#guard let w := {pair with things := pair.things.modify 0 fun t => {t with stats := ("act",0) :: t.stats}}; count (play [(0.1,o 0 "kick" ⟨1,0,0⟩)] w).2 "played" == 0
-- A pass to a person goes to this person, who catches it. Without the order it flies past.
private def catches : Rule Unit := .of "catches" fun _ => #[.order (o 3 "catch")]
#guard let game := flight ++ shots [kick] ++ hands [{}] ++ walk ++ script [(0.5,o 0 "kick" {} 0.6 (some 3))]
  let (w,l) := record (game ++ catches) pair 100
  count l "caught" == 1 && holder? w 2 == some 3 && count (record game pair 100).2 "caught" == 0
-- Pick up, throw, drop, and steal from somebody else. A friend of the thief cannot catch what somebody holds.
#guard let (w,l) := play [(0.1,o 0 "catch"),(0.5,o 0 "throw" ⟨1,0,0.3⟩ 1)]; count l "caught" == 1 && count l "played" == 1 && 10 < (at_ w "ball").x
#guard let (w,l) := play [(0.1,o 0 "catch"),(0.5,o 0 "drop")]; count l "dropped" == 1 && holder? w 2 == none
#guard let near := {pair with things := pair.things.modify 3 fun t => {t with frame := {at_ := ⟨1.4,0,1.1⟩}}}
  let (w,l) := play [(0.1,o 0 "catch"),(0.5,o 3 "catch"),(0.8,o 3 "grab")] near
  count l "stolen" == 1 && holder? w 2 == some 3 && count (play [(0.1,o 0 "catch"),(0.5,o 3 "catch")] near).2 "caught" == 1
-- A dribble keeps the ball near a runner, on the ground and with hops. Without the order the ball stays behind.
private def runs (k : Dribble) : Float × Float :=
  let w := run (flight ++ dribble k ++ hands [{}] ++ walk ++ span [(0,9,o 0 "go" ⟨0.7,0,0⟩),(0.1,0.2,o 0 "catch"),(0,9,o 0 "dribble")]) pair 120
  ((at_ w "a").x,(at_ w "ball").x)
#guard let (a,b) := runs {hop := 1}; 10 < a && (a - b).abs < 1.2
#guard let w := run (flight ++ dribble ++ walk ++ span [(0,9,o 0 "go" ⟨0.7,0,0⟩),(0,9,o 0 "dribble")]) pair 120; 10 < (at_ w "a").x && ((at_ w "a").x - (at_ w "ball").x).abs < 1.5
#guard let w := run (flight ++ dribble ++ walk ++ span [(0,9,o 0 "go" ⟨0.7,0,0⟩)]) pair 120; 5 < (at_ w "a").x - (at_ w "ball").x

-- A runner gets tired and slow, and somebody who stands does not. A body without the meter never does.
#guard let w (m : List (String × Meter)) := {pair with things := pair.things.map fun t => {t with meters := m}}
  let f (m : List (String × Meter)) := run (tires 0.3 ++ walk ++ span [(0,99,o 0 "go" ⟨0,1,0⟩)]) (w m) 400
  let tired := f [("stamina",⟨1,1,0⟩)]
  (at_ tired "a").y + 5 < (at_ (f []) "a").y && (tired.thing? 3).any (·.level "stamina" == 1) && (tired.thing? 0).any (·.level "stamina" < 0.2)

-- High grass takes speed from a stroke and adds to its error, but not for a tool that suits it.
#guard let far (l : List (String × Float)) := (at_ (play [(0.1,o 0 "kick" ⟨1,0,0.3⟩)] {pair with things := pair.things.modify 1 fun t => {t with stats := l}} 60).1 "ball").x
  far [("lie",0.5)] + 8 < far [] && (far [("lie",0.5),("lie:kick",2)] - far []).abs < 0.5
-- A tackle harms and pushes the owner of the ball, also if it fails.
#guard let near := {pair with things := pair.things.modify 3 fun t => {t with frame := {at_ := ⟨1.4,0,1.1⟩}}}
  let (w,l) := record (hands [{},{verb := "tackle",steal := 0.001,harm := 5,knock := 3}] ++ walk ++ script [(0.1,o 0 "catch"),(0.5,o 3 "tackle")]) near 60
  (l.any fun (_,e) => e.kind == "hit" && e.what == "tackle" && e.amount == 5) && (at_ w "a").x < -0.02

/-! ## What a referee sees, and runs through places -/

#guard let w : World := {things := #[floor,ball ⟨0,0,2⟩ ⟨3,0,0⟩,block "wall" ⟨6,0,1⟩ ⟨0.2,9,4⟩],areas := #[air,zone "court:a" ⟨2,0,0⟩ ⟨2,4,2⟩]}
  let (_,l) := record (flight ++ watch) w 400
  count l "enter" "court:a" ≥ 1 && count l "leave" "court:a" ≥ 1 && count l "bounce" "floor, court:a" ≥ 1 && count l "knock" "wall" == 1 && count l "rest" == 1
-- Nobody watches a thing without the stat.
#guard let w : World := {things := #[floor,{ball ⟨0,0,2⟩ with stats := []}],areas := #[zone "court:a" ⟨0,0,0⟩ ⟨2,4,2⟩]}; (record watch w 200).2.all fun (_,e) => e.who != some 1

private def track : World where
  things := #[{person "a" "x" ⟨0,0,0⟩ with facts := [("leg","0")]},floor]
  areas := #[zone "p0" ⟨5,0,0⟩ ⟨1,2,1⟩,zone "p1" ⟨10,0,0⟩ ⟨1,2,1⟩]
#guard let run_ (c : Course) := (record (walk ++ course c ++ span [(0,9,o 0 "go" ⟨1,0,0⟩)]) track 120).2
  count (run_ {places := ["p0","p1"]}) "home" == 1 && count (run_ {places := ["p1","p0"]}) "home" == 0 && count (run_ {places := ["p0","p1"],laps := 2}) "leg" == 2
-- An enemy with the ball at the next place stops a runner. An enemy without it does not.
#guard let w (held : Bool) := {track with things := track.things ++ #[person "b" "y" ⟨5,0.6,0⟩,{ball ⟨5,1,1⟩ with on := if held then some (2,{at_ := ⟨0.4,0,0⟩}) else none}]}
  let f (held : Bool) := (record (walk ++ course {places := ["p0","p1"],chased := true} ++ span [(0,9,o 0 "go" ⟨1,0,0⟩)]) (w held) 120).2
  count (f true) "beaten" == 1 && count (f true) "home" == 0 && count (f false) "beaten" == 0

-- After a caught ball a runner has to touch the last place again. Until then the enemy can stop the runner there, and the next place does not count.
#guard let w (back : String) (x : Float) := {track with things := (track.things.modify 0 fun t => {t with frame := {at_ := ⟨x,0,1.1⟩},facts := [("leg","1"),("back",back)]}) ++
    #[person "b" "y" ⟨5,0.6,0⟩,{ball ⟨5,1,1⟩ with on := some (2,{at_ := ⟨0.4,0,0⟩})}]}
  let f (back : String) (x : Float) := (record (walk ++ course {places := ["p0","p1"],chased := true} ++ span [(0,9,o 0 "go" ⟨1,0,0⟩)]) (w back x) 80).2
  count (f "yes" 7) "beaten" == 1 && count (f "" 7) "home" == 1 && count (f "yes" 7) "home" == 0
-- A quick ball jumps over a hole.
#guard let w (v : Float) : World := {things := #[{ball ⟨0,0,0.11⟩ ⟨v,0,0⟩ with facts := [("leg","0")]},floor],areas := #[zone "p0" ⟨1,0,0⟩ ⟨1,1,1⟩]}
  let f (v : Float) := count (record (course {places := ["p0"],fast := 2}) (w v) 60).2 "home"; f 1.5 == 1 && f 6 == 0

/-! ## Counts and tables -/

#guard ahead 4 2 0 4 2 && !ahead 4 2 0 4 3 && ahead 6 2 7 7 6 && !ahead 0 1 0 0 0
#guard (When.race "p" 4 2).lead? (fun _ => [5,3]) == some 0 && (When.race "p" 3).lead? (fun _ => [1,0,3]) == some 2 &&
  (When.round "h" 9 "s" true).lead? (fun g => if g == "h" then [9,9] else [40,38]) == some 1
#guard (When.round "h" 9 "s" true).lead? (fun g => if g == "h" then [9,8] else [40,38]) == none && (When.tied "h" 9 "s" true).holds fun g => if g == "h" then [9,9] else [4,4]
-- Nobody can catch the leader any more: three hits to none with two shots left, and two holes in front with one left.
#guard let c (d a b : Nat) := fun (g : String) => if g == "d" then [d,d] else [a,b]; let x := When.beyond "d" 5 "h"
  x.lead? (c 3 3 0) == some 0 && x.lead? (c 3 2 0) == none && x.lead? (c 4 1 3) == some 1 && x.lead? (c 5 2 2) == none
#guard let c (a b : Nat) := fun (_ : String) => [a,b]; (When.race "p" 4 2).close "p" 0 (c 3 2) && !(When.race "p" 4 2).close "p" 0 (c 3 3)
#guard ({} : Calls).say 1 2 == "15 : 30" && ({} : Calls).say 3 3 == "deuce" && ({} : Calls).say 4 3 == "advantage server" && ({} : Calls).say 3 0 == "40 : 0"
#guard [football,football 60 1 2 3,shootout,hoops,
  hoops 60 6.75 24 5 1 2.5 2,court,court 11 1 3 2 2 true,volley,links,duel ["a","b"],skins ["a","b"],stableford [("a",3)],diamond].all (·.issues.isEmpty)
#guard ({start := "x",rungs := [{when_ := .race "p" 0,then_ := [.stop "y" .lead]}]} : Table).issues.length == 4

/-! ## Judges -/

private def field : Array Area := #[air,zone "goal:x" ⟨-21,0,1.2⟩ ⟨2,6,2.4⟩,zone "goal:y" ⟨21,0,1.2⟩ ⟨2,6,2.4⟩,zone "centre" ⟨0,0,0⟩ ⟨1,1,1⟩,zone "touchline" ⟨0,20,0⟩ ⟨120,20,40⟩,
  zone "line" ⟨0,10,0⟩ ⟨40,0.1,1⟩,
  zone "end:x" ⟨-30,0,0⟩ ⟨20,20,40⟩,zone "end:y" ⟨30,0,0⟩ ⟨20,20,40⟩,zone "corner:x" ⟨-19,9,0⟩ ⟨1,1,1⟩,zone "corner:y" ⟨19,9,0⟩ ⟨1,1,1⟩,zone "small:x" ⟨-16,0,0⟩ ⟨1,1,1⟩,
    zone "small:y" ⟨16,0,0⟩ ⟨1,1,1⟩,
  zone "spot:x" ⟨-14,0,0⟩ ⟨1,1,1⟩,zone "spot:y" ⟨14,0,0⟩ ⟨1,1,1⟩,zone "box:y" ⟨16,0,1⟩ ⟨8,10,3⟩,zone "bench" ⟨0,-15,0⟩ ⟨1,1,1⟩]
private def two (x : Float := -0.7) : World := {things := #[person "a" "x" ⟨x,0,0⟩,person "b" "y" ⟨14,8,0⟩,floor,ball ⟨0,0,0.11⟩],areas := field}
private def game (t : List Table) (l : List (Float × Order)) (w : World := two) (n : Nat := 260) := record (flight ++ shots [kick,toss] ++ walk ++ watch ++ judge t ++ script l) w n
-- A goal counts, and the other side starts again. A ball over the side line gives a throw, and one over the end line a goal kick.
#guard let (w,l) := game [football] [(3,o 0 "kick" ⟨1,0,0.1⟩)]; goods w "x" "point" == 1 && goods w "y" "point" == 0 && count l "whistle" "kickoff" == 2 && fact w "match" "side" == "y"
#guard let (w,l) := game [football] [(3,o 0 "kick" ⟨0.2,1,0.2⟩)]; count l "whistle" "throw" == 1 && goods w "x" "point" == 0 && fact w "match" "side" == "y" && ((at_ w "ball").y - 10).abs < 1
#guard count (game [football] [(3,o 0 "kick" ⟨1,0.35,0.2⟩)]).2 "whistle" "goalkick" == 1
-- A kick before the whistle does not count, and the other side must not start.
#guard let (w,_) := game [football] [(1,o 0 "kick" ⟨1,0,0.1⟩)]; goods w "x" "point" == 0 && fact w "match" "play" == "kickoff"
-- A player ahead of the last enemies must not get a pass, and one behind them may.
private def offside (x : Float) : Array (Float × Event) :=
  (game [football] [(3,o 0 "kick" ⟨1,0,0.1⟩)] {two with things := two.things ++ #[person "c" "x" ⟨x,0,0⟩,person "d" "y" ⟨10,-8,0⟩]} 200).2
#guard count (offside 12) "whistle" "free" == 1 && count (offside 8) "whistle" "free" == 0
-- Blows are fouls: a penalty in the own box, and the third foul sends the person off.
private def blows (n : Nat) (p : Vec) : Rule Unit := .of "blows" fun w =>
  if 4 ≤ w.time && (w.steps % 120) == 0 && w.steps < 160 + 120*n then #[.hit {source := some 1,target := 0,amount := 1,kind := "kick",at_ := p}] else #[]
private def fouls (n : Nat) (p : Vec) := record (flight ++ shots [kick] ++ walk ++ watch ++ judge [football] ++ blows n p ++
  script [(3,o 0 "kick" ⟨-1,0,0.1⟩ 0.1),(5.8,o 0 "kick" ⟨-1,0,0.1⟩ 0.1),(8.8,o 0 "kick" ⟨-1,0,0.1⟩ 0.1)]) two 640
#guard count (fouls 1 ⟨15,0,1⟩).2 "whistle" "penalty" == 1 && count (fouls 1 ⟨5,0,1⟩).2 "whistle" "free" == 1
#guard let once (n : Nat) := record (judge [{football with rows := [{on := "hit",then_ := [.credit .actor "foul"]}]}] ++ blows n {} ++ flight ++ shots [kick] ++
  script [(3,o 0 "kick" ⟨1,0,0⟩ 0.1)]) two 700
  fact (once 5).1 "b" "off" == "out" && (at_ (once 5).1 "b").y < -10 && fact (once 1).1 "b" "off" == ""
-- Two fouls are a card, and the fouls are gone then. A very hard blow is a card at once that sends off.
private def blow (l : List (Float × Id × Id × Float)) : Rule Unit := .of "blow" fun w => (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick - 1e-9).toArray.map fun (_,a,b,n) =>
  .hit {source := some a,target := b,amount := n,kind := "kick",at_ := ⟨2,0,1⟩}
private def held (t : Table) (l : List (Float × Id × Id × Float)) (k : List (Float × Order)) (n : Nat := 300) :=
  record (flight ++ shots [kick,toss] ++ hands [{}] ++ dribble {hop := 1} ++ walk ++ watch ++ judge [t] ++ blow l ++ script k) two n
private def plain : Table := {football with rows := [{on := "hit",if_ := [.hard 30],then_ := [.credit .actor "card" 2]},{on := "hit",then_ := [.credit .actor "foul"]}]}
#guard let f (l : List (Float × Id × Id × Float)) := (held plain l [(3,o 0 "kick" ⟨1,0,0⟩ 0.1)]).1
  goods (f [(4,1,0,1),(4.5,1,0,1)]) "b" "card" == 1 && goods (f [(4,1,0,1),(4.5,1,0,1)]) "b" "foul" == 0 && fact (f [(4,1,0,1),(4.5,1,0,1)]) "b" "off" == "" &&
    fact (f [(4,1,0,40)]) "b" "off" == "out"
-- Advantage: play goes on while the side keeps the ball. If the others get it soon, play goes back to the place of the foul.
#guard let t := football 60 2 2 3; let (_,l) := held t [(4,1,0,1)] [(3,o 0 "kick" ⟨1,0,0⟩ 0.1)]; count l "advantage" == 1 && count l "whistle" "free" == 0
#guard let t := football 60 2 2 3; let (w,l) := held t [(4,1,0,1)] [(3,o 0 "kick" ⟨1,0.5,0⟩ 0.35),(4.2,o 1 "go"),(4.5,o 1 "kick" ⟨0,1,0⟩ 0.1),(5,o 1 "kick" ⟨0,1,0⟩ 0.1),(5.5,o 1 "kick" ⟨0,1,0⟩ 0.1)]
  count l "advantage" + count l "whistle" "free" == 1 && fact w "match" "play" != ""
-- Nobody walks far with the ball in the hands, and a second dribble does not count.
private def inHand : Table := {hoops with rows := hoops.rows.filter (·.on != "enter"),start := "side",limits := hoops.limits.filter (·.name == "steps")}
private def walks (l : List (Float × Float × Order)) := (record (flight ++ shots [toss] ++ hands [{}] ++ dribble {hop := 1} ++ walk ++ watch ++ judge [inHand] ++ span l) two 260).2
private def taps : List (Float × Float × Order) := [(1.5,1.55,o 0 "dribble"),(1.57,2.2,o 0 "catch")]
#guard count (walks (taps ++ [(3,6,o 0 "go" ⟨0.6,0,0⟩)])) "whistle" "side" == 2 && count (walks taps) "whistle" "side" == 1
#guard count (walks [(1.5,3.2,o 0 "dribble"),(3.25,4.2,o 0 "catch"),(4.5,5.5,o 0 "dribble")]) "whistle" "side" == 2 &&
  count (walks [(1.5,3.2,o 0 "dribble"),(3.25,4.2,o 0 "catch")]) "whistle" "side" == 1
-- In doubles a player serves for a whole game of the side, and then the partner does.
#guard let t : Table := {seconds := 99,start := "s",restarts := [{why := "s",place := .own "centre",turns := true,keeps := some ("game",1)}]}
  let f (n : Nat) := fact (run (judge [t]) {two with things := two.things ++ #[person "c" "x" ⟨-3,0,0⟩,{name := "x",side := "x",goods := [("game",n)]}]} 80) "match" "taker"
  f 0 == "0" && f 1 == "4" && f 2 == "0"

-- The clock: the ends change, a draw goes on with shots from the spot, and the result names a place for each side.
#guard let (w,_) := game [football 3] [(3,o 0 "kick" ⟨1,0,0⟩ 0.1)] two 200; fact w "match" "period" == "1" && ((w.areas.find? (·.at_.x == -21)).any (·.kind == "goal:y"))
#guard let (w,l) := game [football 3,shootout 1 1] [(3.5,o 0 "kick" ⟨1,0,0⟩ 0.1)] {two with things := two.things.modify 1 fun t => {t with frame := {at_ := ⟨1.5,2,1.1⟩}}} 600
  count l "whistle" "penalty" ≥ 1 && fact w "match" "play" != "over"
#guard let t : Table := {seconds := 4,restarts := [{why := "start",place := .own "centre"}],rows := [{on := "enter",what := "goal",then_ := [.give .foes "point"]}]}
  let (w,l) := game [t] [(2,o 0 "kick" ⟨1,0,0.1⟩)]; fact w "match" "winner" == "x" && (l.filterMap fun (_,e) => if e.kind == "over" then some e.amount else none) == #[0,1]
-- Substitutes come only while play stops.
#guard let bench := {person "c" "x" ⟨0,-15,0⟩ with facts := [("off","bench")]}
  let f (t : Float) := (record (flight ++ shots [kick] ++ walk ++ watch ++ judge [football] ++ swaps ++
    script [(3,o 0 "kick" ⟨0,-1,0⟩ 0.1),(t,o 0 "swap" {} 1 (some 4))]) {two with things := two.things.push bench} 200).1
  fact (f 1) "a" "off" == "bench" && fact (f 1) "c" "off" == "" && fact (f 4) "a" "off" == ""

-- An invented contest for three sides: each side has a pit, and a ball in a pit gives a point to both others. The first side with two points wins.
private def pits : Table where
  rows := [{on := "enter",what := "pit",then_ := [.give .foes "point",.stop "start" .owner]}]
  rungs := [{when_ := .race "point" 2,then_ := [.finish .lead]}]
  restarts := [{why := "start",place := .own "ring"}]
private def three : World where
  things := #[person "a" "x" ⟨-0.7,0,0⟩,person "b" "y" ⟨0.7,0,0⟩,person "c" "z" ⟨0,0.7,0⟩,floor,ball ⟨0,0,0.11⟩]
  areas := #[air,zone "ring" ⟨0,0,0⟩ ⟨1,1,1⟩,zone "pit:x" ⟨-9,0,0⟩ ⟨2,2,2⟩,zone "pit:y" ⟨9,0,0⟩ ⟨2,2,2⟩,zone "pit:z" ⟨0,9,0⟩ ⟨2,2,2⟩]
#guard pits.issues == []
#guard let (w,_) := game [pits] [(2,o 0 "kick" ⟨0,1,0⟩ 0.5)] {three with things := three.things.modify 2 fun t => {t with frame := {at_ := ⟨5,5,1.1⟩}}};
  goods w "x" "point" == 1 && goods w "y" "point" == 1 && goods w "z" "point" == 0 && fact w "match" "side" == "z"

/-! ## Computer players of known contests -/

#guard let a := Aims.of football; a.goals == ["goal"] && a.behind && !a.falls
#guard let a := Aims.of court; a.court == some "court" && a.bounces == 2 && a.touches == 1 && (Aims.of volley).bounces == 1 && (Aims.of volley).touches == 3 && (Aims.of volley).single
#guard (Aims.of hoops).falls && (Aims.of links).own && (Aims.of diamond).rival && (Aims.of pits).goals == ["pit"]

private def kicks : List Tool := [{verb := "pass",slow := 3,fast := 18,high := 1,best := 0.2,steady := 0.8},{verb := "kick",slow := 5,fast := 30,high := 1,best := 0.2,steady := 0.8},
  {verb := "throw",held := true,slow := 2,fast := 20,best := 1.8}]
private def teams (mind : String) : World where
  things := #[floor,ball ⟨0,0,0.11⟩,person "a" "x" ⟨-17,0,0⟩ [("keeper",1)] mind,person "b" "x" ⟨-2,4,0⟩ [] mind,person "c" "x" ⟨-5,-4,0⟩ [] mind,person "d" "y" ⟨17,0,0⟩ [("keeper",1)] mind,
    person "e" "y" ⟨2,4,0⟩ [] mind,person "f" "y" ⟨5,-4,0⟩ [] mind]
  areas := field.push (zone "touchline" ⟨0,-20,0⟩ ⟨120,20,40⟩)
private def squad : Coach := {table := football 60,tools := kicks,tactic := {roam := 6},grips := [{verb := "catch",fast := 50,spill := 0.9,needs := some "keeper"}],dribble := some "dribble"}
private def match_ (mind : String) := record (players "m" squad ++ flight ++ shots kicks {run := 1} ++ hands squad.grips ++ dribble ++ watch ++ judge [football 60] ++ walk) (teams mind) 1600
-- They start, pass and go on with play. Players without the name of this coach do nothing.
#guard let (_,l) := match_ "m"; 10 < count l "played" && 3 < ((l.filterMap fun (_,e) => if e.kind == "played" then e.who else none).toList.eraseDups).length
#guard count (match_ "other").2 "played" == 0

-- Two players keep a ball in play over a net, and a service into the net is a fault.
private def rackets : List Tool := [{verb := "serve",held := true,slow := 5,fast := 45,high := 2.9,best := 2.6,top := 1000},
  {verb := "swing",slow := 4,fast := 35,reach := 1.1,high := 2.4,best := 1,top := 1500}]
private def small : Thing := {ball ⟨0,0,0.11⟩ with mass := 0.058,parts := #[{shape := .ball 0.033,bounce := 0.75}],stats := [("ball",1),("drag",0.55),("lift:spin",0.6),("roll",0.05)]}
/-- Players look through it. -/
private def sheer (t : Thing) : Thing := {t with stats := ("sheer",1) :: t.stats}
private def net : World where
  things := #[floor,small,person "a" "x" ⟨-12.5,0,0⟩ [] "m",person "b" "y" ⟨12.5,0,0⟩ [] "m",sheer (block "net" ⟨0,0,0.46⟩ ⟨0.05,12,0.92⟩)]
  areas := #[air,zone "court:x" ⟨-5.95,0,0⟩ ⟨11.9,8.2,3⟩,zone "court:y" ⟨5.95,0,0⟩ ⟨11.9,8.2,3⟩,zone "box0:x" ⟨-3.2,2.05,0⟩ ⟨6.4,4.1,1⟩,zone "box1:x" ⟨-3.2,-2.05,0⟩ ⟨6.4,4.1,1⟩,
    zone "box0:y" ⟨3.2,-2.05,0⟩ ⟨6.4,4.1,1⟩,zone "box1:y" ⟨3.2,2.05,0⟩ ⟨6.4,4.1,1⟩,zone "serve0:x" ⟨-12,-1,0⟩ ⟨1,1,1⟩,zone "serve1:x" ⟨-12,1,0⟩ ⟨1,1,1⟩,zone "serve0:y" ⟨12,1,0⟩ ⟨1,1,1⟩,
      zone "serve1:y" ⟨12,-1,0⟩ ⟨1,1,1⟩]
#guard let (_,l) := record (players "m" {table := court,tools := rackets,noise := 0.8} ++ flight ++ shots rackets ++ watch ++ judge [court] ++ walk) net 1600;
  1 ≤ count l "point" "point" && 8 < count l "played" "swing"
#guard let low := {net with things := net.things.map fun t => {t with facts := []}}
  let (w,l) := record (flight ++ shots rackets ++ watch ++ judge [court] ++ walk ++ script [(2,o 2 "serve" ⟨1,0,-0.12⟩ 0.5),(5,o 2 "serve" ⟨1,0,-0.12⟩ 0.5)]) low 300
  count l "point" "fault" == 1 && goods w "y" "point" == 1 && goods w "x" "fault" == 0

-- Three in a row over a high net: with more touches the players pass to each other first.
-- Two partners. If they must hit in turn, nobody hits twice without the partner between.
#guard let f (alternate : Bool) : Nat :=
    let t := court 11 1 1 2 2 alternate
    let w := {net with things := net.things ++ #[person "c" "x" ⟨-7,2,0⟩ [] "m",person "d" "y" ⟨7,-2,0⟩ [] "m"]}
    let l := (record (players "m" {table := t,tools := rackets,noise := 0.5} ++ flight ++ shots rackets ++ watch ++ judge [t] ++ walk) w 2400).2
    (l.foldl (init := (([] : List Id),0)) fun (last,n) (_,e) => if e.kind == "whistle" then ([],n) else if e.kind != "played" then (last,n) else
      let i := e.who.getD 0; let mate : Id := if i == 2 then 5 else if i == 5 then 2 else if i == 3 then 6 else 3
      (i :: last.filter (fun j => j != i && j != mate),if last.contains i then n + 1 else n)).2
  f true * 3 < f false
private def hit : List Tool := [{verb := "serve",held := true,slow := 5,fast := 25,high := 2.9,best := 2.4},{verb := "hit",slow := 2,fast := 22,reach := 1,high := 2.7,best := 1.5}]
private def sand : World where
  things := #[floor,ball ⟨0,0,0.11⟩,person "a" "x" ⟨-6,2,0⟩ [] "m",person "b" "x" ⟨-2,-1,0⟩ [] "m",person "c" "y" ⟨6,2,0⟩ [] "m",person "d" "y" ⟨2,-1,0⟩ [] "m",
    sheer (block "net" ⟨0,0,1.8⟩ ⟨0.05,9,1⟩)]
  areas := #[air,zone "court:x" ⟨-4.5,0,0⟩ ⟨9,9,3⟩,zone "court:y" ⟨4.5,0,0⟩ ⟨9,9,3⟩,zone "serve:x" ⟨-9.3,0,0⟩ ⟨1,1,1⟩,zone "serve:y" ⟨9.3,0,0⟩ ⟨1,1,1⟩]
#guard let t := volley 4 1 3 4; let (w,l) := record (players "m" {table := t,tools := hit} ++ flight ++ shots hit ++ watch ++ judge [t] ++ walk) sand 2400
  fact w "match" "play" == "over" && 1 ≤ count l "assist" && goods w (fact w "match" "winner") "set" == 1

-- Each side brings its own ball into two cups, and the strokes decide.
private def clubs : List Tool := [{verb := "putt",rolls := true,slow := 0.2,fast := 12,high := 0.6,best := 0.1},{verb := "iron",slow := 5,fast := 35,high := 0.6,best := 0.1,top := -3000}]
private def own (side : String) (y : Float) : Thing :=
  let stats := [("ball",1),("watched",1),("drag",0.25),("lift:spin",0.3),("roll",0.1),("fade",0.04)]
  {ball ⟨0,y,0.03⟩ with side,stats,mass := 0.046,facts := [("leg","0")],parts := #[{shape := .ball 0.0213,bounce := 0.5}]}
private def links_ : World where
  things := #[{floor with parts := #[{shape := .box ⟨900,900,1⟩,damp := 0.7}]},own "x" 0,own "y" 1,person "a" "x" ⟨-2,0,0⟩ [] "m",person "b" "y" ⟨-2,2,0⟩ [] "m"]
  areas := #[air,zone "tee0" ⟨0,0,0⟩ ⟨3,3,1⟩,zone "cup0" ⟨50,10,0⟩ ⟨2,2,0.4⟩,zone "tee1" ⟨55,10,0⟩ ⟨3,3,1⟩,zone "cup1" ⟨60,0,0⟩ ⟨2,2,0.4⟩]
#guard let c : Course := {places := ["cup0","cup1"]}
  let (w,l) := record (players "m" {table := links 2,tools := clubs,places := c.places} ++ flight ++ shots clubs ++ watch ++ course c ++ judge [links 2] ++ walk) links_ 9000
  fact w "match" "play" == "over" && goods w "x" "hole" == 2 && goods w "x" "stroke" + goods w "y" "stroke" == count l "played" && 4 ≤ count l "played"

-- Two sides play each hole against each other. The ball that is farther away plays first, and a side with two holes in front with one left has won.
#guard let c : Course := {places := ["cup0","cup1","cup1"],fast := 3}; let t := duel c.places
  let w := {links_ with areas := links_.areas ++ #[zone "tee2" ⟨50,0,0⟩ ⟨3,3,1⟩],things := links_.things ++ #[{name := "y",side := "y",goods := [("won",2)]}]}
  let (w,l) := record (players "m" {table := t,tools := clubs,places := c.places} ++ flight ++ shots clubs ++ watch ++ course c ++ judge [t] ++ walk) w 9000
  let turns := l.filterMap fun (_,e) => if e.kind == "played" then e.who else none
  fact w "match" "winner" == "y" && goods w "y" "won" + goods w "x" "won" ≥ 2 && goods w "x" "hole" < 3 && turns.size ≥ 2 && turns[0]! != turns[1]!

-- Three holes for points and for one prize each. A level hole leaves its prize for the next one.
private def strokes_ (l : Array (Float × Event)) (man ball : Id) : List Nat := Id.run do
  let mut out := []
  let mut n := 0
  for (_,e) in l do
    if e.kind == "played" && e.who == some man then n := n + 1
    if (e.kind == "leg" || e.kind == "home") && e.who == some ball then out := out ++ [n]; n := 0
  return out
private def holes (t : Table) (seed : Nat) := let c : Course := {places := ["cup0","cup1","cup2"],fast := 3}
  let areas := #[air] ++ ((List.range 3).flatMap fun k => let x := if k % 2 == 0 then 0 else 60
    [zone s!"tee{k}" ⟨x,10*k.toFloat,0⟩ ⟨3,3,1⟩,zone s!"cup{k}" ⟨60 - x,10*k.toFloat + 5,0⟩ ⟨0.8,0.8,0.4⟩]).toArray
  record (players "m" {table := t,tools := clubs,places := c.places} ++ flight ++ shots clubs ++ watch ++ course c ++ judge [t] ++ walk)
    {links_ with seed,areas,things := links_.things.modify 4 fun t => {t with stats := [("hand",6),("walk",7)]}} 9000
#guard let (w,l) := holes (stableford [("cup0",3),("cup1",2),("cup2",2)]) 2; let sum (i b : Id) := ((strokes_ l i b).zip [3,2,2]).foldl (fun n (k,par) => n + (par + 2 - k)) 0
  goods w "x" "point" == sum 3 1 && goods w "y" "point" == sum 4 2 && sum 3 1 != sum 4 2 && fact w "match" "play" == "over"
#guard let (w,l) := holes (skins ["cup0","cup1","cup2"]) 5
  let (x,y,_) := ((strokes_ l 3 1).zip (strokes_ l 4 2)).foldl (init := (0,0,1)) fun (x,y,pot) (a,b) => if a < b then (x + pot,y,1) else if b < a then (x,y + pot,1) else (x,y,pot + 1)
  goods w "x" "skin" == x && goods w "y" "skin" == y && 1 < x && fact w "match" "play" == "over"

-- Throws into hoops with a dribble by hand, steals, and a time for each attack.
private def hands_ : List Grip := [{verb := "catch"},{verb := "steal",steal := 0.25,rough := 0.2,rest := 1}]
private def arms : List Tool := [{verb := "throw",held := true,slow := 2,fast := 16,high := 2.4,best := 2}]
private def court_ (t : Table) : Coach := {table := t,tools := arms,grips := hands_,dribble := some "dribble",hope := 0.5,tactic := {gap := 0.5,stand := 1,grab := 0.3,spots := [(6.5,0.5),(4.5,5)]}}
private def hall : World where
  things := #[floor,ball ⟨0,0,0.12⟩,person "a" "x" ⟨-9,0,0⟩ [] "m",person "b" "x" ⟨-2,-4,0⟩ [] "m",person "c" "y" ⟨9,0,0⟩ [] "m",person "d" "y" ⟨2,4,0⟩ [] "m",
    block "board" ⟨-13.56,0,3.4⟩ ⟨0.05,1.8,1.1⟩,block "board" ⟨13.56,0,3.4⟩ ⟨0.05,1.8,1.1⟩]
  areas := #[air,zone "hoop:x" ⟨-12.6,0,3⟩ ⟨0.45,0.45,0.1⟩,zone "hoop:y" ⟨12.6,0,3⟩ ⟨0.45,0.45,0.1⟩,zone "centre" ⟨0,0,0⟩ ⟨1,1,1⟩,zone "out" ⟨0,18,0⟩ ⟨60,20,40⟩,zone "out" ⟨0,-18,0⟩ ⟨60,20,40⟩,
    zone "out" ⟨24.5,0,0⟩ ⟨20,60,40⟩,zone "out" ⟨-24.5,0,0⟩ ⟨20,60,40⟩,zone "line:x" ⟨-8.5,0,0⟩ ⟨1,1,1⟩,zone "line:y" ⟨8.5,0,0⟩ ⟨1,1,1⟩]
#guard let t := hoops 90; let (w,l) := record (players "m" (court_ t) ++ flight ++ shots arms ++ hands hands_ ++
    dribble {hop := 1} ++ watch ++ judge [t] ++ walk) hall 3200
  1 ≤ count l "point" "point" && goods w "x" "point" + goods w "y" "point" ≥ 2 && 1 ≤ count l "stolen" && 10 < count l "played" "dribble"

-- A foul after the limit of a side gives so many free throws as the table says, and a good one leads to the next.
#guard let f (free : Nat) :=
    let t := {hoops 60 6.75 24 5 1 2.5 free with start := "side"}
    record (players "m" (court_ t) ++ flight ++ shots arms ++ hands hands_ ++ dribble {hop := 1} ++ watch ++ judge [t] ++ walk ++ blow [(4.5,4,2,1)]) hall 1000
  let ((a,k),(b,l)) := (f 1,f 2); count k "whistle" "line" == 1 && goods a "x" "line" == 1 && 2 ≤ goods b "x" "line" && goods b "x" "line" ≤ 2*count l "point" "team"
-- Who can jump does it for a ball that is too high for the hands, and not for a low or a much too high one.
#guard let f (z j : Float) : Nat :=
    let w := {things := #[floor,ball ⟨-4,0,z⟩ ⟨8,0,2⟩,{person "a" "x" ⟨0,0,0⟩ [] "m" with stats := [("walk",6),("jump",j),("watched",1)]},person "b" "y" ⟨9,9,0⟩ [] "m",
      {name := "match",kind := "contest",facts := [("play","on"),("last","3")]}]
              areas := hall.areas}
    (List.range 30).countP fun k => (run (players "m" (court_ hoops) ++ walk) w (k+1)).orders.any fun (x : Order) => x.who == 2 && x.verb == "jump"
  0 < f 3.2 5 && f 3.2 0 == 0 && f 1.5 5 == 0 && f 8 5 == 0

-- One side throws, and the other strikes and runs around the bases.
private def bases : Course := {places := ["base1","base2","base3","plate"],chased := true,single := true}
private def bats : List Tool := [{verb := "throw",held := true,slow := 5,fast := 38,high := 2.4,best := 1.8},
  {verb := "bat",slow := 15,fast := 34,high := 1.8,best := 1,borrow := 0.2,pull := 40,thin := 0.035,blur := 0.03}]
private def nine : List Vec := [⟨18,0,0⟩,⟨-5,0,0⟩,⟨21,-17,0⟩,⟨33,-9,0⟩,⟨33,9,0⟩,⟨21,17,0⟩,⟨60,35,0⟩,⟨75,0,0⟩,⟨60,-35,0⟩]
private def park : World where
  things := #[floor,{ball ⟨18,0,0.1⟩ with mass := 0.145,parts := #[{shape := .ball 0.037,bounce := 0.5}],stats := [("ball",1),("drag",0.35),("roll",0.1)]}] ++
    (nine.zipIdx.map fun (p,k) => person s!"x{k}" "x" p [("pitch",if k == 0 then 1 else 0)] "m").toArray ++ (nine.zipIdx.map fun (p,k) => person s!"y{k}" "y" ⟨-10 - k.real,p.y,0⟩ [] "m").toArray
  areas := #[air,zone "mound" ⟨18,0,0⟩ ⟨1,1,1⟩,zone "plate" ⟨0,-0.9,0⟩ ⟨1.5,1.5,1⟩,zone "strike" ⟨0,0,1⟩ ⟨0.5,0.5,0.9⟩,zone "back" ⟨-3,0,1⟩ ⟨1,20,10⟩,zone "base1" ⟨19.4,-19.4,0⟩ ⟨1.5,1.5,1⟩,
    zone "base2" ⟨38.8,0,0⟩ ⟨1.5,1.5,1⟩,zone "base3" ⟨19.4,19.4,0⟩ ⟨1.5,1.5,1⟩,zone "foul" ⟨-52,0,0⟩ ⟨100,300,80⟩,zone "stand" ⟨150,0,0⟩ ⟨100,300,80⟩]
#guard let t := diamond 2; let grips : List Grip := [{verb := "catch",fast := 60}]
  let (_,l) := record (players "m" {table := t,tools := bats,noise := 0.5,places := bases.places,grips} ++ flight ++ shots bats ++ hands grips ++ watch ++ course bases ++ judge [t] ++ walk) park 6000
  3 ≤ count l "played" "bat" && 1 ≤ count l "leg" && 2 ≤ count l "point" "out"
-- After a change of the jobs the player `n` of the one side stands at the place of the player `n` of the other side. Nobody moves before it, and a player without a partner stays.
#guard let men := [(1,"x"),(2,"y"),(3,"x"),(4,"y"),(5,"x"),(6,"z")]
  men.map (fun (i,_) => seat men "x" "y" i) == [2,1,4,3,5,6] && men.map (fun (i,_) => seat men "x" "x" i) == [1,2,3,4,5,6]
-- In 40 trials a thin bat hits some balls weakly and misses some. Without an error of the height it always meets them in the middle.
#guard let f (blur : Float) := (List.range 40).filterMap fun seed =>
    let w : World := {things := #[floor,ball ⟨0.7,0,1⟩,person "a" "x" {}],areas := #[air],seed}
    ((record (shots [{bats[1]! with windup := 0,blur,error := 0}] ++ span [(0,1,o 2 "bat" ⟨1,0,0⟩)]) {w with gravity := 0} 3 |>.2.toList).find? fun (_,e) => e.kind == "played").map (·.2.amount)
  let all := f 0; let some_ := f 0.08
  all.length == 40 && some_.length < 40 && 20 < some_.length && all.all (fun x => (x - 34).abs < 1) && some_.any (· < 28)

/-! ## Senses, tactics and ground -/

-- A wall hides an enemy, a net does not, and a partner who sees the enemy tells it. Nobody sees behind the own back.
private def eyes (wall : Option Thing) (x : Float := 6) : World := ready {things := #[floor,person "a" "x" ⟨0,0,0⟩,person "b" "x" ⟨0,9,0⟩,person "c" "y" ⟨x,0,0⟩] ++ wall.toArray,steps := 1}
private def known (c : Coach) (w : World) (rows : List Nat) : Bool :=
  let men := w.all.filter fun (_,t) => 0 < t.legs
  let notes : Notes := {ids := men.map (·.1),seen := (Array.range 9).map fun k => (if k % 4 == 0 then 0 else -1e9,{},{})}
  (believed w c men {} (looks w {c with react := 0} men (some ⟨9,0,1⟩) {} notes) rows).any (·.side == "y")
private def some_ : Coach := {table := football,tools := kicks}
#guard let wall := block "wall" ⟨3,0,1⟩ ⟨0.2,4,3⟩;
  known some_ (eyes none) [0] && !known some_ (eyes (some wall)) [0] && known some_ (eyes (some (sheer wall))) [0] && known some_ (eyes (some wall)) [0,1]
#guard !known some_ (eyes none (-6)) [0] && known {some_ with view := 360} (eyes none (-6)) [0] && known {some_ with knows := true} (eyes none (-6)) [0] &&
  !known {some_ with sight := 4} (eyes none) [0]

-- The coach changes the tactic by the score and the clock, and mistakes in a coach have a text.
#guard let c : Coach := {some_ with tactic := {name := "a"},plans := [{low := 1,left := 60,tactic := {name := "b"}}]}
  (c.now 1 50).name == "b" && (c.now 1 70).name == "a" && (c.now 0 50).name == "a" && some_.issues == [] &&
  ({some_ with dribble := some "kick",tactic := {plays := [{name := "p",stages := []},{name := "q",on := "no",stages := [[.free]]}]}} : Coach).issues.length == 3

-- A set play brings a player to its spot in front of the other goal, and in a zone defence a player who does not go for the ball stands in front of the own goal.
private def still_ (k : Tactic) (side : String) : World := run (players "m" {squad with tactic := k,tools := []} ++ walk) {teams "m" with
  things := (teams "m").things.push {name := "match",kind := "contest",facts := [("play","on"),("last",if side == "x" then "4" else "7")]}} 200
#guard let w := still_ {plays := [{name := "p",stages := [[.free,.spot 6 3],[.free,.spot 4 (-3)]],seconds := 1}]} "x"; ((at_ w "c") - ⟨17,-3,1.1⟩).flat.length < 0.5
#guard let w := still_ {zone := [(8,4),(8,-4)],slide := 0,press := 0} "x"; ((at_ w "f") - ⟨13,-4,1.1⟩).flat.length < 1

-- A screen stands beside the enemy who is nearest to the partner, and without the play nobody does.
#guard let f (k : Tactic) : Float :=
    let t := teams "m"; let on := t.things.map fun u => if u.side == "y" then {u with facts := []} else u
    let w := run (players "m" {squad with tactic := k,tools := []} ++ walk) {t with things := on.push {name := "match",kind := "contest",facts := [("play","on"),("last","3")]}} 200
    (((w.things[4]!).at_ - (w.things[6]!).at_).flat.length)
  f {plays := [{name := "p",stages := [[.free,.screen 0]],seconds := 9}]} < 1.3 && 2 < f {}
-- A feint is a short run to the other side before the way past an enemy.
#guard let f (feint : Float) := (List.range 12).filterMap fun k =>
    let place (i : Nat) (t : Thing) : Thing := if i == 3 then {t with frame := {at_ := ⟨-0.7,0,1.1⟩}} else if i < 4 then t else
      {t with facts := [],frame := {at_ := if i == 7 then ⟨2,0.3,1.1⟩ else ⟨0,15,1.1⟩}}
    let w := {teams "m" with things := ((teams "m").things.mapIdx place).push {name := "match",kind := "contest",facts := [("play","on"),("last","3")]}}
    ((run (players "m" {squad with tactic := {feint,carry := 1000,shoot := 0,pass := 0}}) w (k+1)).orders.find? fun o => o.who == 3 && o.verb == "go").map fun o => decide (0 < o.aim.y)
  (f 1).eraseDups == [true,false] && (f 0).eraseDups == [false]

-- The same players play on a slope, on ice, and on a deck that moves with three meters per second.
private def ground (f : World → World) : Array (Float × Event) :=
  (record (players "m" squad ++ flight ++ shots kicks {run := 1} ++ hands squad.grips ++ dribble ++ watch ++ judge [football 60] ++ walk)
  (f (teams "m")) 1600).2
private def lively (l : Array (Float × Event)) : Bool := 10 < count l "played" && 3 < ((l.filterMap fun (_,e) => if e.kind == "played" then e.who else none).toList.eraseDups).length
#guard lively (ground fun w => {w with things := w.things.modify 0 fun t => {t with frame := {t.frame.turn {} ⟨1,0,0⟩ 3 with at_ := t.at_}}})
#guard lively (ground fun w => {w with things := w.things.map fun t => if 0 < t.legs then {t with stats := ("grip",0.15) :: t.stats} else t})
#guard let deck := fun (w : World) =>
    let on (a : Area) : Thing := let (kind,side) := Zone.split a.kind
      {name := a.kind,kind,side,solid := false,parts := #[{shape := .box a.size}],frame := {at_ := a.at_},on := some (0,{at_ := a.at_ + ⟨0,0,0.5⟩})}
    {w with things := (w.things.modify 0 fun t => {t with drive := .path #[{},⟨600,0,0⟩] 400}) ++ (w.areas.filter (·.density ≤ 0)).map on,areas := w.areas.filter (0 < ·.density)}
  lively (ground deck)

-- On the far side of a planet and on a deck that turns, the same rules play inside the frame of a mark. Without it they fail.
private def laid (w : World) (base : Thing) (f : Blockout.Frame) : World :=
  let put (g : Blockout.Frame) : Blockout.Frame := ⟨f.toWorld g.at_,f.dir g.ex,f.dir g.ey,f.dir g.ez⟩
  let fixed (t : Thing) : Thing := let (b,g) := (base.frame,put t.frame); {t with frame := g,on := some (0,⟨b.toLocal g.at_,b.dirLocal g.ex,b.dirLocal g.ey,b.dirLocal g.ez⟩)}
  let zoned (a : Area) : Thing := let (kind,side) := Zone.split a.kind; {name := a.kind,kind,side,solid := false,parts := #[{shape := .box a.size}],frame := {at_ := a.at_}}
  {w with things := #[base] ++ (w.things.extract 1 w.things.size).map (fun t => if t.mass ≤ 0 then fixed t else {t with frame := put t.frame,velocity := f.dir t.velocity}) ++
            ((w.areas.filter (·.density ≤ 0)).map zoned).map fixed ++ #[fixed {name := "mark",solid := false}]
          areas := #[{air with at_ := f.at_,size := ⟨900,900,900⟩}]}
private def play_ := players "m" squad ++ flight ++ shots kicks {run := 1} ++ hands squad.grips ++ dribble ++ watch ++ judge [football 60]
private def planet : World := {laid (teams "m") {name := "planet",parts := #[{shape := .ball 1500}]} ⟨⟨1500,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨1,0,0⟩⟩ with gravity := 0,wells := [{at_ := {},radius := 1500}]}
private def spun (rate : Float) : World := laid (teams "m") {name := "deck",parts := #[{shape := .box ⟨300,300,1⟩}],frame := {at_ := ⟨0,0,-0.5⟩},drive := .turn Vec.up rate} {}
#guard lively (record (upon "mark" play_ ++ walk) planet 1200).2 && !lively (record (play_ ++ walk) planet 1200).2
#guard lively (record (upon "mark" play_ ++ walk) (spun 5) 1200).2

-- An enemy who always plays to one side gets a habit in the notes of players that learn.
#guard let f (learn : Float) := (List.range 6).foldl (init := ({} : Notes)) fun n _ => study {ready {things := #[floor,person "a" "x" ⟨0,0,0⟩,person "b" "y" ⟨9,0,0⟩,ball ⟨0,0,1⟩ ⟨20,5,0⟩]} with
    events := #[{kind := "played",who := some 1,whom := some 3,what := "swing",at_ := ⟨0,0,1⟩}]} learn n
  (f 1).habits.any (·.2 < -0.5) && (f 0).habits.isEmpty

-- A player who must avoid a pond at the next place plays short of it.
#guard let f (avoid : List String) : List Event :=
    let w := {links_ with seed := 1,things := links_.things.filter (·.side != "y"),areas := links_.areas.push (zone "pond" ⟨50,10,0⟩ ⟨16,16,1⟩)}
    let c : Course := {places := ["cup0","cup1"],fast := 3}
    let l := (record (players "m" {table := links 2,tools := clubs,places := c.places,avoid,noise := 0} ++ flight ++ shots clubs {} ++ watch ++ course c ++ judge [links 2] ++ walk) w 1000).2
    (l.filterMap fun ((_,e) : Float × Event) => if e.kind == "played" then some e else none).toList
  let off (l : List Event) := (l[1]?).any fun e => 5 < (e.at_.y - e.at_.x/5).abs
  off (f ["pond"]) && !off (f [])

-- With `dare` a runner leaves for the next place while the enemy holds the ball. A thrower sometimes throws to the place of a runner who stands far from it, and never to a runner who stands in it.
private def stands (off : Float) (on : String) (seed : Nat := 0) : World :=
  let things := ((park.things.modify 1 fun b => {b with on := some (2,{at_ := ⟨0.5,0,0⟩})}).modify 4 fun t => {t with frame := {at_ := ⟨20,-18,1.1⟩}}).modify 11 fun t =>
    {t with frame := {at_ := ⟨19.4 + off,-19.4 + off,1.1⟩},facts := ("leg","1") :: t.facts}
  {park with seed,things := things.push {name := "match",kind := "contest",facts := [("play",on),("ready","yes"),("last","2"),("side","x"),("taker","2"),("rival","12")]}}
private def nine_ : Coach := {table := diamond 2,tools := bats,places := bases.places}
#guard let f (dare : Float) := (at_ (run (players "m" {nine_ with dare} ++ walk) (stands 0 "on") 60) "y0").x; f 3 > 22 && (f 0 - 19.4).abs < 0.1
#guard let f (off : Float) := (List.range 20).countP fun seed => (run (players "m" {nine_ with lead := 1.4*off}) (stands off "pitch" seed) 1).orders.any fun o => o.verb == "throw" && o.aim.y < -0.5
  0 < f 3 && f 3 < 20 && f 0 == 0

/-! ## The better side wins -/

/-- So many games with new seeds in which the side `y` is slower and has a worse hand. The results are the lead of the side `x` over all games, and how much was scored in one minute. With `low` the
lower number wins, and without `worse` the sides are equal. -/
private def games {σ : Type} [Inhabited σ] (rules : Rule σ) (w : World) (ticks runs : Nat) (good : String := "point") (low : Bool := false) (worse : Bool := true)
    (hand : Float := 3) : Lab.ScoreSum × Float :=
  let w : World := {w with things := w.things.map fun (t : Thing) =>
    if worse && t.side == "y" && 0 < t.legs then {t with stats := [("hand",hand),("walk",4.5),("catch",0.5),("keep",0.5)] ++ t.stats} else t}
  let l := (List.range runs).map fun k =>
    let (w,l) := record rules {w with seed := 500 + k} ticks
    let sum (side : String) := l.foldl (fun n ((_,e) : Float × Event) => if e.kind == "point" && e.what == good && e.whom == w.head? side then n + e.amount else n) (0 : Float)
    (sum "x",sum "y",w.time)
  (.of (l.map fun (a,b,_) => some (if a == b then 0 else if (b < a) != low then 1000 else -1000)),l.foldl (fun n (a,b,_) => n + a + b) 0/(l.foldl (fun n (_,_,t) => n + t) 0/60))
/-- The lead is larger than two and a half standard errors, and the points for each minute lie in the usual range of the table. -/
private def sound (name : String) (r : Lab.ScoreSum × Float) : Bool := r.1.above && usual.any fun (n,_,a,b) => n == name && a ≤ r.2 && r.2 ≤ b
private def sportive (t : Table) := players "m" {squad with table := t} ++ flight ++ shots kicks {run := 1} ++ hands squad.grips ++ dribble ++ watch ++ judge [t] ++ walk

-- This plays 12 games of one minute.
#guard sound "football" (games (sportive (football 300)) (teams "m") 2400 12)
-- This plays 6 games of one minute, and 4 games of equal sides.
#guard let rules := players "m" {table := court,tools := rackets,noise := 0.8} ++ flight ++ shots rackets ++ watch ++ judge [court] ++ walk
  sound "court" (games rules net 2400 6) && !(games rules net 2400 4 (worse := false)).1.above
-- This plays 8 games of one minute.
#guard sound "volley" (games (players "m" {table := volley,tools := hit} ++ flight ++ shots hit {quick := 12,stretch := 4,run := 2} ++ watch ++ judge [volley] ++ walk) sand 2400 8)
-- This plays 8 games of one minute.
#guard sound "hoops" (games (players "m" (court_ hoops) ++ flight ++ shots arms ++ hands hands_ ++ dribble {hop := 1} ++ watch ++ judge [hoops] ++ walk) hall 2400 8)
-- This plays 5 games over four long holes with small cups. On easy holes the same players are nearly equal.
#guard let c : Course := {places := ["cup0","cup1","cup2","cup3"],fast := 3}
  let hole (n : Nat) (tee cup : Vec) : List Area := [zone s!"tee{n}" tee ⟨3,3,1⟩,zone s!"cup{n}" cup ⟨0.4,0.4,0.4⟩]
  let w := {links_ with areas := #[air] ++ (hole 0 {} ⟨120,10,0⟩ ++ hole 1 ⟨125,10,0⟩ ⟨15,0,0⟩ ++ hole 2 ⟨10,0,0⟩ ⟨100,-60,0⟩ ++ hole 3 ⟨105,-60,0⟩ ⟨15,10,0⟩).toArray}
  let r := games (players "m" {table := links 4,tools := clubs,places := c.places} ++ flight ++ shots clubs {} ++ watch ++ course c ++ judge [links 4] ++ walk) w 10000 5 "stroke" true (hand := 6)
  let each := r.2*10000/2400/8 -- two players and four holes
  r.1.above && 2 ≤ each && each ≤ 6

/-! ## Questions of a design -/

-- What a thrower throws against what a striker expects. A striker who expects the other throw misses more often.
private def throws : List Tool := [{verb := "quick",held := true,slow := 20,fast := 38,high := 2.4,best := 1.8,error := 0.3},
  {verb := "slow",held := true,slow := 12,fast := 20,high := 2.4,best := 1.8,error := 0.3}]
private def duelists (a g : String) (seed : Nat) : Nat × Nat :=
  let pitcher : Coach := {table := diamond 99 1,tools := throws.filter (·.verb == a),places := bases.places,grips := [{verb := "catch",fast := 60}],noise := 0.3}
  let things := (park.things.filter fun t => ["x0","x1","y0"].contains t.name || t.side == "").map fun (t : Thing) => if t.side == "y" then {t with facts := [("mind","b")]} else t
  let l := (record (players "m" pitcher ++ players "b" {pitcher with tools := [bats[1]!],guess := some g} ++ flight ++ shots (throws ++ bats) ++ hands pitcher.grips ++ watch ++ course bases ++
    judge [diamond 99 1] ++ walk) {park with seed,things} 1800).2
  (count l "played" "bat",count l "missed" "bat")
-- This plays 3 games for each of the four pairs. A plus says that the thrower is better: more swings in the air than hits.
#guard let l := ["quick","slow"]; let t := grid l l 3 fun a g k => let (hit,air) := duelists a g k; some (if hit < air then 1000 else if air < hit then -1000 else 0)
  let at_ (i j : Nat) : Int := ((t.getD i []).getD j {}).sum
  at_ 0 0 < at_ 0 1 && at_ 1 1 ≤ at_ 1 0 && (t.all fun r => r.all (·.games == 3))
#guard let s (n : Int) : Lab.ScoreSum := .of (List.replicate 10 (some n)); unanswered ["a","b","c"] [[s 0,s 1000],[s 1000,s (-1000)],[s 0,s 0]] == ["a"]

-- Each side has its own coach.
private def against (a b : Coach) (seed : Nat) := let t := football 300
  let other (t : Thing) : Thing := if t.side == "y" then {t with facts := t.facts.map fun (k,x) => (k,if k == "mind" then "b" else x)} else t
  let w := {teams "m" with seed := 900 + seed,things := (teams "m").things.map other}
  record (players "m" {a with table := t} ++ players "b" {b with table := t} ++ flight ++ shots kicks {run := 1} ++ hands squad.grips ++ dribble ++ watch ++ judge [t] ++ walk) w 2400
-- Who shoots from anywhere does not win clearly against the coach. This plays only 6 games, each start with both sides, so it finds a large lead and no small one.
#guard let bad := squad.tricks.filter (·.1 == "shoot always")
  let t := grid bad [("coach",squad)] 6 fun a b k => let even := k % 2 == 0; let (w,l) := if even then against a.2 b.2 (k/2) else against b.2 a.2 (k/2)
    some (if even then result w l "x" "y" else result w l "y" "x")
  bad.length == 1 && unanswered ["shoot always"] t == []
-- This plays 4 games. Who never shoots loses against the coach. The tricks change the habits and drop the plans.
#guard let bad := squad.tricks.filter (·.1 == "never shoot")
  let t := grid [("coach",squad)] bad 4 fun a b k => let (w,l) := against a.2 b.2 k; some (result w l "x" "y")
  bad.length == 1 && unanswered ["coach"] t == ["coach"] && squad.tricks.length == 8 && ({squad with plans := [{tactic := {}}]} : Coach).tricks.all (·.2.plans.isEmpty)
-- Each stroke of a run has its points, and a tool that nobody uses is a fault.
#guard let (w,l) := against squad squad 4; let t := tries w l ["kick","pass"]; let byTool := mix t (·.verb) ["kick","pass","head"]
  let goal (s : String) : Vec := if s == "x" then ⟨20,0,0⟩ else ⟨-20,0,0⟩
  t.size == count l "played" "kick" + count l "played" "pass" && mixFaults byTool false == ["nobody plays 'head'"] &&
    (byTool.map (·.points.abs)).foldl (· + ·) 0 == (goods w "x" "point" + goods w "y" "point").toFloat && ((mix t (bands goal [14,28])).map (·.count)).foldl (· + ·) 0 == t.size
#guard mixFaults [{name := "a",count := 9,points := 1},{name := "b",count := 1}] == ["almost all play 'a'","'b' gives no point"]
-- A perfect stroke reaches the near places, an enemy comes in time to some of them, and no tool reaches the far one.
#guard let l := reached (teams "m") 2 1 ⟨0,0,0.11⟩ [⟨5,0,0⟩,⟨20,2.5,2⟩,⟨200,0,0⟩,⟨-10,0,0⟩] kicks
  l.map (fun r => (r.tool.isSome,decide (0 < r.late))) == [(true,false),(true,false),(false,false),(true,true)]
#guard let z : Zone := {kind := "goal",at_ := ⟨20,0,1⟩,size := ⟨2,6,2⟩,holds := fun p => p.y < 1}; (z.spread 3).length == 6

/-! ## Moments -/

-- Three presses give power and error. One press alone gives no stroke.
private def presses (l : List Float) := (record (gauge "set" "kick" ++ script (l.map fun t => (t,o 0 "set" ⟨1,0,0⟩)) ++ shots [kick]) pair 160).2
#guard count (presses [0.51,1.21,2.31]) "swing" == 1 && count (presses [0.51]) "swing" == 0

/-! ## Seasons -/

private def league : League Float := {play := fun l s => (l,quick l 1.4 0.2 20 1 s)}
#guard league.issues 6 == [] && (({league with points := [1,1],finals := 9} : League Float).issues 6).length == 3
#guard let r := league.season #[2,0,0,-2] 7; r.rounds == 6 && r.log.length == 12 && r.champion == some 0 && (r.table.map (·.won)).foldl (· + ·) 0 == (r.table.map (·.lost)).foldl (· + ·) 0 &&
  1 ≤ r.settled
-- Finals, a contest with five sides in each round, and a career in which members grow older.
#guard let r := ({league with finals := 4,best := 3} : League Float).season #[3,0,0,-1,-1] 3; r.champion == some 0
#guard let r := ({play := fun l _ => (l,.of (l.map Int.ofNat)),points := [10,6,4],level := none,field := true,rounds := 4,boost := 2} : League Nat).season #[1,5,3,2,4] 1;
  (r.table.map fun s => (s.who,s.points)) == [(1,50),(4,30),(2,20),(3,0),(0,0)] && r.settled == 4
#guard let l : League Float := {league with between := fun m order _ => order.foldl (init := m) fun m i => m.modify i (· + if order.head? == some i then -3 else 0.5)};
  (l.career #[2,0,0] 4 5).1.eraseDups.length > 1
-- A member is a squad with the skill and the energy of each player. Two of four play. They tire, and all rest between the rounds. Who changes the lineup beats the same squad that never does.
#guard let skill (x : Float × Float) := x.1*x.2
  let lineup (turns : Bool) (m : List (Float × Float)) : List Nat := ((List.range 4).mergeSort fun a b => let f k := let x := m.getD k (0,0); if turns then skill x else x.1; f b ≤ f a).take 2
  let l : League (Bool × List (Float × Float)) := {
    play := fun l s => let teams := l.map fun (t,m) => lineup t m
      (l.zipWith (fun (t,m) on => (t,m.zipIdx.map fun ((a,e),k) => (a,if on.contains k then e*0.6 else e))) teams,
        quick (l.zipWith (fun (_,m) on => on.foldl (fun n k => n + skill (m.getD k (0,0))) 0) teams) 1.4 0.2 20 1 s)
    rest := fun (t,m) => (t,m.map fun (a,e) => (a,min 1 (e + 0.2))),legs := 4}
  let man := [(3,1),(2.9,1),(2.8,1),(2.7,1)]; let wins (a b : Bool) := (List.range 12).countP fun s => (l.season #[(a,man),(b,man)] s).champion == some 0
  10 ≤ wins true false && wins false true ≤ 2
#guard league.hopeful [{who := 0,points := 9},{who := 1,points := 4},{who := 2,points := 7}] (fun _ => 1) == [0,2]
-- Two members with equal points: the meetings between them decide, and not the scores against others.
#guard let l : List Standing := [{who := 0,points := 6,plus := 9,gained := [(1,0),(2,6)]},{who := 1,points := 6,plus := 2,gained := [(0,6),(2,0)]},{who := 2,points := 3,gained := [(0,0),(1,3)]}]
  (league.sort l).map Standing.who == [0,1,2] && ({league with breakers := [.between]}.sort l).map Standing.who == [1,0,2]
-- The story of a contest: the first side was behind by two and won with the last score.
#guard story 2 [(1,1),(1,1),(0,2),(1,1),(0,2)] == {winner := some 0,scores := 5,settled := 1,turns := 1,behind := 2,close := true}
#guard (story 2 [(0,1),(1,1),(0,1),(0,1)]).settled == 0.75 && (story 2 [(0,1),(1,1)]).winner == none && (story 3 [(0,4),(1,5),(2,6)] true).winner == some 0
-- A season inside a world: the event at the end of a contest gives the points. The end of another contest, or of a game of turns, gives none.
#guard let over (who : Id) (amount : Float) (what : String := "match") (whom : Option Id := some 9) : Change := .event {kind := "over",who := some who,whom,amount,what}
  let ends : Rule Unit := .of "ends" fun w => if w.steps == 2 then #[over 0 0,over 1 1,over 1 0 "other",over 1 0 "match" none] else if w.steps == 4 then #[over 0 0,over 1 0] else #[]
  let f (c : String) := run (standings (contest := c) ++ ends) {things := #[{name := "x",side := "x"},{name := "y",side := "y"}]} 10
  goods (f "match") "x" "league" == 4 && goods (f "match") "y" "league" == 1 && goods (f "") "y" "league" == 4

/-! ## All together: a ball game of three sides on a ship, with the five first rules in the same list -/

private def ship : Thing where
  name := "ship"
  mass := 60000
  frame := {at_ := ⟨0,0,0.5⟩}
  velocity := ⟨3,0,0⟩
  parts := #[{shape := .box ⟨24,24,1⟩}]
private def deck (kind side : String) (p size : Vec) : Thing := {name := kind,kind,side,solid := false,parts := #[{shape := .box size}],on := some (0,{at_ := p}),frame := {at_ := p + ship.at_}}
private def punch : Rules.Fight.Attack := {verb := "punch",amount := 10,kind := "punch",reach := 1,knock := 2}
private def onShip : World where
  things := #[ship,ball ⟨0,0,1.11⟩ ⟨3,0,0⟩,person "a" "x" ⟨-0.7,0,1⟩,person "b" "y" ⟨0.7,0,1⟩,person "c" "z" ⟨5,5,1⟩,deck "ring" "" ⟨0,0,0.5⟩ ⟨1,1,1⟩,deck "pit" "x" ⟨-9,0,0.5⟩ ⟨2,4,3⟩,
    deck "pit" "y" ⟨9,0,0.5⟩ ⟨2,4,3⟩,
    deck "pit" "z" ⟨0,9,0.5⟩ ⟨4,2,3⟩]
  areas := #[air,{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨900,900,40⟩,density := 1000,drag := 0.3}]
private def sports := flight ++ shots [kick] ++ watch ++ judge [pits]
private def first := walk ++ fluid ++ strikes [punch] ++ ride ++ trade
-- The ship sails, the place for a new start goes with it, a ball in a pit counts, and a blow on the deck still harms.
#guard let (w,l) := record (sports ++ first ++ script [(2,o 2 "kick" ⟨0,1,0.02⟩ 0.5),(2.5,o 2 "punch" ⟨1,0,0⟩)]) onShip 240
  3 < (at_ w "ship").x && goods w "x" "point" == 1 && goods w "y" "point" == 1 && goods w "z" "point" == 0 && ((at_ w "ball") - (at_ w "ship")).flat.length < 1 && 1 ≤ count l "hit" &&
    count l "over" == 0
-- The order of the rules in the list does not matter.
#guard let orders := script [(2,o 2 "kick" ⟨0,1,0.02⟩ 0.5)]; let a := run (sports ++ first ++ orders) onShip 200;
  let b := run (orders ++ first ++ sports) onShip 200; at_ a "ball" == at_ b "ball" && goods a "x" "point" == goods b "x" "point"
-- A ball that leaves the ship floats on the sea.
#guard let (w,_) := record (sports ++ first ++ script [(2,o 2 "kick" ⟨0,-1,0.5⟩ 0.8)]) onShip 400; (at_ w "ball").y < -12 && (at_ w "ball").z.abs < 0.3
