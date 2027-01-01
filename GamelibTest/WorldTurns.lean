import Gamelib.World
import Gamelib.World.Rules.Turns
import Gamelib.World.Rules.TurnsBoard
import Gamelib.World.Rules.TurnsCheck
import Gamelib.World.Rules.TurnsLab
import Gamelib.World.Rules.TurnsMind
import Gamelib.World.Rules.TurnsRoom
import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.TurnsState
import Gamelib.World.Rules.TurnsTiles
import Gamelib.World.Rules.TurnsWrite

/-! Turns, boards, skills, states, cards, closed games, rooms and computer players inside the one world. The last group puts all of them beside the rules for walking, water, blows, vehicles and
trade. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Turns Gamelib.World.Rules.Turns.Text
open Gamelib.World.Rules.Fight (Attack)
open Blockout (Vec)

private def person (name side : String) (x y : Float) (stats : List (String × Float) := []) (facts : List (String × String) := []) (z : Float := 1.1) : Thing where
  name
  side
  facts
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_ := ⟨x,y,z⟩}
  stats := ("walk",5) :: stats
  meters := [("health",⟨30,30,0⟩)]
private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨50,50,1⟩
private def player (name side : String) (goods : List (String × Nat) := []) : Thing := {name,side,goods,meters := [("health",⟨20,20,0⟩),("mana",⟨3,9,0⟩)]}

private def sea : Area := {name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}

private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w => (l.filter fun (t,_) => w.time ≤ t + 1e-6 && t + 1e-6 < w.time + w.tick).toArray.map fun (_,o) => .order o
private def has (w : World) (name : String) : Thing := ((w.find? name).bind w.thing?).getD default
private def health (w : World) (name : String) : Float := (has w name).level "health"
private def kinds (l : Array (Float × Event)) (kind : String) : List Id := l.toList.filterMap fun (_,e) => if e.kind == kind then e.who else none
private def heard (l : Array (Float × Event)) (kind : String) (what : String := "") : Bool := l.any fun (_,e) => e.kind == kind && (what == "" || e.what == what)

private def cut : Skill := {name := "cut",does := [.hit .target 10],target := some (.foe .user .it &&& .here .it),reach := 30}
private def three (mode : String) (stats : List (String × Float) := []) (facts : List (String × String) := []) : World where
  things := #[floor,person "a" "x" 0 0 [("initiative",100)],person "b" "y" 3 0 [("initiative",150)],person "c" "z" 0 3 [("initiative",80)],scene mode [1,2,3] stats facts]
  tick := 1/10
private def eager : Rule Unit := .of "eager" fun w => #[1,2,3].filterMap fun i => if (w.thing? i).any (choosing w i) then some (.order {who := i,verb := "cut",target := some (i%3 + 1)}) else none
private def base := walk ++ turns ++ skills [cut]

/-! ## Turns -/

-- One after the other by seat or by speed. Without an order everybody waits, and an order out of turn does nothing.
#guard (kinds (record (base ++ eager) (three "each") 18).2 "used").take 4 == [1,2,3,1]
#guard (kinds (record (base ++ eager) (three "each" [("fast",1)]) 18).2 "used").take 4 == [2,1,3,2]
#guard (kinds (record (base ++ eager) (three "each" [("rotate",1)]) 25).2 "used").take 5 == [1,2,3,2,3]
#guard let (w,l) := record (base ++ script [(0.5,{who := 2,verb := "cut",target := some 1})]) (three "each") 20
  kinds l "turn" == [1] && heard l "cannot" "cut>act" && health w "a" == 30
-- On a time line the fast one acts more often. In real time everybody acts when the own wait is over.
#guard let l := kinds (record (base ++ eager) (three "clock") 24).2 "used"; l.take 4 == [2,1,3,2] && l.count 3 < l.count 2
#guard let l := kinds (record (base ++ eager) (three "live") 28).2 "used"; l.count 3 ≤ l.count 2 && 4 ≤ l.length
-- A phase goes around until all have passed. Then the next phase begins.
#guard let (_,l) := record (base ++ script [(0.3,{who := 1,verb := "pass"}),(0.6,{who := 2,verb := "pass"}),(0.9,{who := 3,verb := "pass"})]) (three "around bid;each play") 14
  kinds l "turn" == [1,2,3,1] && heard l "phase" "play"
-- Whole sides act together: both friends have their turn at the same time.
#guard let w := three "sides"
  let w := {w with things := (w.things.push {person "d" "x" 0 (-3) with ties := [(4,"seat",9)]})}
  (kinds (record (base ++ script ([1,5,2].map fun i => (i.toFloat*0.1 + 0.2,{who := i,verb := "cut",target := some 3}))) w 16).2 "turn").take 3 == [1,5,2]
-- Somebody can come first in the rest of the round, or last.
#guard let hurry (front : Bool) (i : Id) : Skill := {name := "hurry",does := [.hurry (.one (.named (if i == 2 then "b" else "c"))) front]}
  let play (front : Bool) (i : Id) := kinds (record (walk ++ turns ++ skills [hurry front i] ++
    script [(0.3,{who := 1,verb := "hurry"}),(1.1,{who := 2,verb := "pass"}),(1.1,{who := 3,verb := "pass"})])
    (three "each") 14).2 "turn"
  (play true 3).take 3 == [1,3,2] && (play false 2).take 3 == [1,3,2] && (play true 2).take 3 == [1,2,3]
-- Somebody can lose a turn. A limit of time ends a turn, and a limit of rounds ends the scene.
#guard let w := three "each" [("limit",0.5),("rounds",2)]
  let w := {w with things := w.things.modify 2 fun t => {t with stats := ("skip",1) :: t.stats}}
  let (v,l) := record base w 60
  (kinds l "turn").take 3 == [1,2,3] && kinds l "skipped" == [2,2] && heard l "over" && (v.find? "scene").isNone
-- The scene ends with the last enemy, and the winner is free again.
#guard let (w,l) := record (base ++ mortal ++ eager) (three "each" [("ends",1)]) 90
  (w.all.filter fun (_,t) => t.side != "").size == 1 && heard l "over" && w.marks.all (·.stat != "act")

-- Secret orders: nobody sees them in the world, and with a beat of 0 both strike at once.
private def weak (name side : String) (x initiative : Float) : Thing := {person name side x 0 [("initiative",initiative)] with meters := [("health",⟨10,30,0⟩)]}
private def duel (beat : Float) : World × Array (Float × Event) :=
  record (base ++ mortal ++ script [(0.3,{who := 1,verb := "cut",target := some 2}),(0.6,{who := 2,verb := "cut",target := some 1})])
    {things := #[floor,weak "a" "x" 0 100,weak "b" "y" 3 200,scene "together" [1,2] [("beat",beat)]],tick := 1/10} 16
#guard (duel 0).1.all.size == 1 && ((duel 0.3).1.find? "b").isSome && ((duel 0.3).1.find? "a").isNone
#guard let w := run (base ++ script [(0.3,{who := 1,verb := "cut",target := some 2})]) (three "together") 5
  (has w "scene").fact? "queue" == some "1" && !(w.all.any fun (_,t) => t.facts.any fun (_,v) => v == "cut")

-- The rest of the world runs on, or it stands still around the scene. Somebody who waits cannot walk.
private def busy (still : Float) : World :=
  run (walk ++ turns ++ script ((List.range 20).flatMap fun k => [1,2,4].map fun i => (k.toFloat/10,{who := i,verb := "go",aim := ⟨1,0,0⟩})))
    {things := #[floor,person "a" "x" 0 0,person "b" "y" 0 3,scene "each" [1,2] [("still",still)],person "c" "" 0 6],tick := 1/10} 20
#guard let w := busy 0; 4 < (has w "a").at_.x && (has w "b").at_.x < 1 && 4 < (has w "c").at_.x
#guard (has (busy 20) "c").at_.x < 1

-- Enemies that see each other start a scene. A wall between them prevents it.
#guard let play (wall : Bool) := record (walk ++ turns ++ encounters) {things := #[floor,person "a" "x" 0 0 [("meets",8)],person "b" "y" 5 0,person "c" "" 40 0] ++
    if wall then #[block "wall" ⟨2.5,0,2⟩ ⟨0.2,20,4⟩] else #[]} 5
  heard (play false).2 "encounter" && !heard (play true).2 "clash" && (seatsOf (play false).1 (((play false).1.find? "scene").getD 0)).size == 2

/-! ## Skills, states and reactions -/

private def flame : Skill where
  name := "flame"
  does := [.hit .target (.stat .user "art" * 2) "fire",.give .target "burn" 2]
  target := some (.foe .user .it &&& .body .it)
  reach := 10
  sight := true
  costs := [.meter .user "mana" 2]
private def heavy : Skill := {cut with name := "heavy",windup := 1,does := [.hit .target 20],cool := 3}
private def burn : State := {name := "burn",on := "second",pulse := [.hit .target 1 "fire"]}
private def bear : State := {name := "bear",on := "turned",stats := [("power",2,0),("take",0.5,0)]}
private def fury : State := {name := "fury",on := "",stats := [("power",.pick (.le 0 (.level .it "fury")) (1 + 0.5 * .level .it "fury") (2/(2 - .level .it "fury")),0)]}
private def mage : Thing := {person "a" "x" 0 0 [("art",4)] with meters := [("health",⟨30,30,0⟩),("mana",⟨3,9,0⟩)]}
private def magic (foe : Thing) (orders : List (Float × Order)) (n : Nat := 40) (more : Array Thing := #[]) : World × Array (Float × Event) :=
  record (walk ++ turns ++ skills [cut,flame,heavy] ++ states [burn,bear,fury] ++ script orders) {things := #[floor,mage,foe] ++ more,tick := 1/10} n
private def burnHim : List (Float × Order) := [(0.1,{who := 1,verb := "flame",target := some 2}),(0.5,{who := 1,verb := "flame",target := some 2})]

-- No scene is necessary. The mana is enough for one flame, and then the target burns for two seconds.
#guard let (w,l) := magic (person "b" "y" 5 0) burnHim; health w "b" == 20 && heard l "cannot" "flame>cost" && (has w "b").level "burn" == 0
-- Resistance is a stat: half of it, nothing of it, or healing by another name. A safe target does not burn either.
#guard health (magic (person "b" "y" 5 0 [("take:fire",0.5)]) burnHim).1 "b" == 25 && health (magic (person "b" "y" 5 0 [("take:fire",0),("resist:burn",0)]) burnHim).1 "b" == 30
-- Too far, or behind a wall.
#guard health (magic (person "b" "y" 15 0) burnHim).1 "b" == 30 && health (magic (person "b" "y" 5 0) burnHim (more := #[block "wall" ⟨2.5,0,2⟩ ⟨0.2,20,4⟩])).1 "b" == 30
-- A skill with a windup can be stopped, and it must rest.
#guard let hit := [(0.1,({who := 1,verb := "heavy",target := some 2} : Order)),(1.5,{who := 1,verb := "heavy",target := some 2})]
  health (magic (person "b" "y" 5 0) hit).1 "b" == 10 && heard (magic (person "b" "y" 5 0) hit).2 "cannot" "heavy>cool" &&
  heard (magic (person "b" "y" 5 0) [(0.1,{who := 1,verb := "heavy",target := some 2}),(0.5,{who := 1,verb := "cancel"})]).2 "fizzled"
-- A form and a stage are states. Both change the same stat.
#guard let strong (l : List (String × Meter)) := (magic {person "b" "y" 5 0 with stats := [("take",1)]} [] 2 #[{person "c" "z" 0 5 with meters := ("health",⟨30,30,0⟩) :: l}]).1
  (strong []).stat 3 "power" 1 == 1 && (strong [("bear",⟨3,9,0⟩)]).stat 3 "power" 1 == 2 && (strong [("fury",⟨1,6,-6⟩)]).stat 3 "power" 1 == 1.5 &&
  (strong [("fury",⟨-2,6,-6⟩)]).stat 3 "power" 1 == 0.5 && (strong [("bear",⟨3,9,0⟩),("fury",⟨0,6,-6⟩)]).stat 3 "take" 1 == 0.5
-- The preview shows the chance before the order.
#guard let s : Skill := {cut with does := [.roll 0.75 [.hit .target (.die 5)] []]}
  (s.preview {things := #[floor,mage,person "b" "y" 5 0]} {who := 1,verb := "cut",target := some 2}).toList.map (fun (p,c) => (p,match c with | .hit h => h.amount | _ => 0)) == [(0.75,3)]
-- A taunt protects friends, and nobody can aim at a veiled enemy.
#guard let w (s : List (String × Float)) : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0,person "c" "y" 0 3 s]}
  cut.fits (w []) 1 1 == #[2,3] && cut.fits (w [("taunt",1)]) 1 1 == #[3] && cut.fits (w [("veil",1)]) 1 1 == #[2]
-- Cover needs no cells: a low wall hides a part of the body.
#guard let w (h : Float) : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 6 0,block "wall" ⟨5,0,h/2⟩ ⟨0.3,4,h⟩]}
  coverOf (w 0.01) 1 2 == 0 && 0 < coverOf (w 1) 1 2 && coverOf (w 1) 1 2 < 1 && coverOf (w 4) 1 2 == 1

-- A summoned wolf takes a seat from the next round on and fights for the side of the user. A member from the bench takes the seat of another one.
private def call : Skill := {name := "call",does := [.spawn (person "wolf" "" 0 0) (offset := ⟨0,-2,0⟩)]}
private def change : Skill := {name := "change",target := some (.mine "bench"),does := [.learn .this "zone" "bench",.learn .target "zone" ""],reach := 1e9}
#guard let (w,l) := record (walk ++ turns ++ skills [cut,call] ++ script [(0.3,{who := 1,verb := "call"}),(0.9,{who := 2,verb := "pass"}),(1.2,{who := 3,verb := "pass"}),(1.5,
    {who := 1,verb := "pass"}),(1.8,{who := 2,verb := "pass"}),(2.1,{who := 3,verb := "pass"}),(2.4,{who := 5,verb := "cut",target := some 2})]) (three "each") 27
  (has w "wolf").side == "x" && (kinds l "turn").contains 5 && health w "b" == 20
#guard let w := three "each"
  let w := {w with things := w.things.push {person "r" "x" 0 9 [] [("zone","bench")] with ties := [(1,"owner",1),(4,"seat",0.5)]}}
  let (w,l) := record (walk ++ turns ++ skills [change] ++ script [(0.3,{who := 1,verb := "change",target := some 5}),(0.9,{who := 2,verb := "pass"}),(1.2,{who := 3,verb := "pass"})]) w 18
  !inPlay (has w "a") && inPlay (has w "r") && kinds l "turn" == [1,2,3,5]
-- A blow in two parts, and a rest that counts turns.
#guard let twice : Skill := {cut with then_ := [[.hit .target 5]],cool := 1,cools := "turn"}
  let (w,l) := record (walk ++ turns ++ skills [twice] ++ eager) (three "each") 33
  health w "b" ≤ 15 && (kinds l "hit").length % 2 == 0 && 4 ≤ (kinds l "used").length
-- A part that waits, a part for each enemy, and a copy of a card.
#guard let late_ : Skill := {name := "late",does := [.later 0.5 [.each (.all (.foe .user .it &&& .body .it)) [.hit .target 3]]]}
  let w (n : Nat) := run (walk ++ skills [late_] ++ script [(0.1,{who := 1,verb := "late"})]) (three "each") n
  health (w 5) "b" == 30 && health (w 12) "b" == 27 && health (w 12) "c" == 27 && health (w 12) "a" == 30
#guard let twin : Skill := {name := "twin",does := [.copy (.all (.mine "hand")) .user "grave"]}
  let w := run (skills [twin] ++ script [(0.1,{who := 0,verb := "twin"})]) {things := #[player "p" "x",card "a" 0 "hand",card "b" 0 "hand"],tick := 1/10} 6
  (pile w 0 "hand").size == 2 && (pile w 0 "grave").size == 2
-- Push, jump to a place, and take over.
#guard let w : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0],tick := 1/10}
  let s (name : String) (l : List Act) : Skill := {name,target := some (.foe .user .it &&& .body .it),does := l}
  let play (o : Order) := run (walk ++ skills [s "shove" [.shove .target 5],s "leap" [.leap .target (some .user) ⟨-2,0,0⟩],s "charm" [.seize .target]] ++ script [(0.1,o)]) w 8
  3.5 < (has (play {who := 1,verb := "shove",target := some 2}) "b").at_.x && ((has (play {who := 1,verb := "leap",target := some 2}) "b").at_.x + 2).abs < 0.1 &&
  (has (play {who := 1,verb := "charm",target := some 2}) "b").side == "x" && (has (play {who := 1,verb := "charm",target := some 1}) "b").side == "y"

/-! ## Cells on any land -/

private def board (grid : String) (columns rows : Float) (at_ : Vec := {}) : Thing := {name := "board",frame := {at_},stats := [("cell",1),("columns",columns),("rows",rows)],facts := [("grid",grid)]}
private def steps (n : Float) : List (String × Float) := [("steps",n)]
private def look (things : Array Thing) : World × Cells := let w := World.ready {things,tick := 1/10}; (w,(Cells.look? w ((w.find? "board").getD 0)).getD default)
#guard let (w,b) := look #[floor,board "square" 9 9,person "a" "x" 0 0 (steps 2)]; (b.orders w 2).size == 12
#guard let (w,b) := look #[floor,board "diagonal" 9 9,person "a" "x" 0 0 (steps 2)]; (b.orders w 2).size == 24
#guard let (w,b) := look #[floor,board "hex" 9 9,person "a" "x" 0.25 0 (steps 2)]; (b.orders w 2).size == 18
-- A wall, an enemy and deep mud change the way. A flyer does not care.
private def field (fly : Float := 0) : World × Cells := look #[floor,board "square" 5 1,person "a" "x" (-2) 0 [("steps",9),("fly",fly)],block "wall" ⟨0.5,0,1⟩ ⟨0.1,3,2⟩]
#guard ((field).2.orders field.1 2).size == 2 && ((field 1).2.orders (field 1).1 2).size == 4
#guard let (w,b) := look #[floor,board "square" 5 1,person "a" "x" (-2) 0 (steps 9),person "b" "y" 0 0]; (b.orders w 2).size == 1
#guard let (w,b) := look #[floor,board "square" 5 1,person "a" "x" (-2) 0 (steps 3),{block "mud" ⟨-1,0,0.05⟩ ⟨1,1,0.1⟩ with stats := [("cost",3)]}]; (b.orders w 2).size == 1
-- The walk takes time, and a ready enemy shoots at the first step that it sees.
private def ready_ : Reaction := {on := "stepped",role := .any,bearer := .holds .it "ready",if_ := .foe .it .cause &&& .sees .it .cause,does := [.hit .cause 12,.fill .this "ready" (-1)]}
#guard let w : World := {things := #[floor,board "square" 9 9,person "a" "x" (-4) 0 (steps 8),{person "b" "y" 4 4 with meters := [("health",⟨30,30,0⟩),("ready",⟨1,1,0⟩)]}],tick := 1/10}
  let (v,l) := record (walk ++ boards ++ reactions [ready_] ++ script [(0.1,{who := 2,verb := "move",aim := ⟨4,0,0⟩})]) w 20
  (kinds l "stepped").length == 4 && (kinds l "arrived").length == 1 && ((has v "a").at_.x).abs < 0.01 && health v "a" == 18
-- Take a walk back, but not after anything else has happened.
#guard let play (undo : Float) (shout : Bool) :=
    let walker : Thing := {person "a" "x" 0 0 with meters := [("health",⟨30,30,0⟩),("steps",⟨5,9,0⟩)]}
    let b := board "square" 9 9
    let noise : Rule Unit := .of "noise" fun w => if shout && w.steps == 15 then #[.event {kind := "opened",who := some 0}] else #[]
    let w := run (walk ++ boards ++ noise ++ script [(0.1,{who := 2,verb := "move",aim := ⟨2,0,0⟩}),(1.8,{who := 2,verb := "undo"})])
      {things := #[floor,{b with stats := ("undo",undo) :: b.stats},walker],tick := 1/10} 24
    ((has w "a").at_.x.round,(has w "a").level "steps")
  play 1 false == (0,5) && play 0 false == (2,3) && play 1 true == (2,3)
-- Show the player where enemies can hit.
#guard let (w,b) := look #[floor,board "square" 9 1,person "a" "x" (-4) 0,person "b" "y" 4 0 (steps 2)]; b.threatened w 2 (fun _ => 1) == [5,6,7,8]

/-! ## Cards -/

private def bolt : Skill where
  name := "bolt"
  card := some (.name .it "bolt" &&& .mine "hand")
  target := some (.foe .user .it &&& .here .it)
  does := [.hit .target 5]
  into := "grave"
  costs := [.meter .user "mana" 1]
  open_ := true
private def blaze : Skill where
  name := "blaze"
  card := some (.name .it "blaze" &&& .mine "hand")
  target := some (.foe .user .it &&& .here .it)
  does := [.area {name := "blaze",kind := "fire",at_ := {},size := ⟨3,3,3⟩} (some .target) 2]
  into := "grave"
private def wolf : Skill := {name := "wolf",card := some (.name .it "wolf" &&& .mine "hand"),does := [.learn .this "woke" "no"],into := "field",costs := [.meter .user "mana" .given],amounts := [1,2]}
private def bite : Skill where
  name := "bite"
  card := some (.name .it "wolf" &&& .mine "field" &&& ~~~.fact .it "woke" "no")
  target := some (.foe .user .it &&& .here .it)
  does := [.hit .target (.stat .this "force")]
private def nope : Skill where
  name := "nope"
  card := some (.name .it "nope" &&& .mine "hand")
  fast := 1
  open_ := true
  target := some (.kind .it "link" &&& .foe .user (.owner .it))
  does := [.deny .target]
  into := "grave"
/-- A big card from two others whose levels add up to 6. -/
private def titan : Skill where
  name := "titan"
  card := some (.name .it "titan" &&& .mine "vault")
  does := []
  into := "field"
  costs := [.cards (.mine "hand" &&& .has .it "level") 2 3 "grave" (some (.stat .it "level",6,6))]
private def deal_ : Skill := {name := "deal",does := [.draw .user 3 (refill := some "grave")]}
private def book := [bolt,blaze,wolf,bite,nope,titan,deal_]
private def wake : Reaction := {on := "turn",role := .any,bearer := .zone .it "field" &&& .same (.owner .it) .cause,does := [.learn .this "woke" "yes"]}
private def table (cards : List Thing) : World := {things := #[player "p" "x",player "q" "y",scene "each" [0,1]] ++ cards.toArray,tick := 1/10}
private def game := turns ++ skills book ++ reactions [wake]
private def inZone (w : World) (owner : Id) (z : String) : Nat := (pile w owner z).size
private def mine (name zone : String) (stats : List (String × Float) := []) : Thing := card name 0 zone stats

-- Draw: a deck that is too short takes the used cards. A missing card is an event.
#guard let (w,l) := record (game ++ script [(0.3,{who := 0,verb := "deal"})]) (table [mine "a" "deck",mine "b" "grave",mine "c" "grave",mine "d" "hand"]) 6
  inZone w 0 "hand" == 4 && inZone w 0 "grave" == 0 && !heard l "short"
#guard let (w,l) := record (game ++ script [(0.3,{who := 0,verb := "deal"})]) (table [mine "a" "deck"]) 6; inZone w 0 "hand" == 1 && (kinds l "short").length == 2
-- The bolt waits for answers. The other player can stop it, and it costs its card all the same.
private def shoot (answer : Bool) : World × Array (Float × Event) :=
  record (game ++ script ([(0.3,{who := 0,verb := "bolt",target := some 1})] ++ if answer then [(0.6,{who := 1,verb := "nope",target := some 5}),(0.9,{who := 0,verb := "pass"}),(1.2,
      {who := 1,verb := "pass"}),(1.5,{who := 0,verb := "pass"}),(1.9,{who := 1,verb := "pass"}),(2.3,{who := 0,verb := "pass"})]
    else [(0.6,{who := 1,verb := "pass"}),(0.9,{who := 0,verb := "pass"})])) (table [mine "bolt" "hand",card "nope" 1 "hand"]) 30
#guard health (shoot false).1 "q" == 15 && health (shoot true).1 "q" == 20 && heard (shoot true).2 "denied" "bolt" && inZone (shoot true).1 0 "grave" == 1
-- A unit arrives, wakes at the next turn of its owner and strikes. The mana for X is paid.
#guard let (w,l) := record (game ++ script [(0.3,{who := 0,verb := "wolf",amount := 2}),(0.9,{who := 1,verb := "pass"}),(1.3,
    {who := 0,verb := "bite",target := some 1})]) (table [mine "wolf" "hand" [("force",3)]]) 20
  health w "q" == 17 && (has w "p").level "mana" == 1 && !heard l "cannot"
-- The parts must fit the sum.
#guard let play (l : List Float) := run (game ++ script [(0.3,{who := 0,verb := "titan"})]) (table (mine "titan" "vault" :: l.map fun x => mine "part" "hand" [("level",x)])) 6
  inZone (play [1,2,4]) 0 "field" == 1 && inZone (play [1,2,4]) 0 "hand" == 1 && inZone (play [1,2,2]) 0 "field" == 0
-- Turn cards up until one stops it.
#guard let turnUp (last : String) :=
    ((perform (table [card "c" 1 (place := 3),card last 1 (place := 2),card "c" 1 (place := 1)]) {user := 0} [.turnUp (.named "q") 3 (.name .it "stop") "clock" "grave"] default).1.toList.filterMap
      fun | .learn _ "zone" z => some z | _ => none)
  turnUp "c" == ["clock","clock","clock"] && turnUp "stop" == ["grave","grave"]
-- The owner knows the hand and nobody the deck. Another player cannot tell two hands apart.
#guard let w := table [mine "a" "hand",mine "b" "deck"]; knows w 0 3 && !knows w 1 3 && !knows w 0 4
-- One kind of limit says the size, the copies, the points, and a card that asks for a deck without doubles.
#guard let limits : List Limit := [{words := "cards",least := 3,most := 9},{words := "copies of",each := true,most := 2,own := fun t => if 0 < t.base "rare" then some 1 else none},
    {words := "points",value := (·.base "cost"),most := 10},{words := "doubles of",each := true,most := 1,if_ := (·.any (·.name == "lone"))}]
  let c (name : String) (stats : List (String × Float) := []) := mine name "deck" stats
  deckFaults limits [c "a",c "a",c "b"] == [] && deckFaults limits [c "a" [("rare",1)],c "a" [("rare",1)]] == ["cards: 2, at least 3","copies of a: 2, at most 1"] &&
  deckFaults limits [c "a" [("cost",6)],c "b" [("cost",6)],c "c"] == ["points: 12, at most 10"] && deckFaults limits [c "a",c "a",c "lone"] == ["doubles of a: 2, at most 1"]
-- A card can set fire to a ship or to anything else with a body. The world does not need a scene for it.
#guard let w := run (game ++ fluid) {things := #[player "p" "x",{block "ship" ⟨20,0,0.5⟩ ⟨10,4,2⟩ 20000 with side := "y"},mine "blaze" "hand"],areas := #[sea]} 3
  let w := run (game ++ fluid) {w with orders := #[{who := 0,verb := "blaze",target := some 1}]} 3
  (w.areasAt "fire" (has w "ship").at_).size == 1 && (run (game ++ fluid) w 100).areas.size == 1

/-! ## Changes that last, mirrors, extra turns, lanes and exact chances -/

private def act (name : String) (does : List Act) (tags : List String := []) : Skill := {name,target := some (.body .it),does,tags}
private def order (t : Float) (who : Id) (verb : String) (target : Option Id := none) : Float × Order := (t,{who,verb,target})
/-- Play skills without a scene: `a`, `b` and `c` are the things 1, 2 and 3. -/
private def free (l : List Skill) (orders : List (Float × Order)) (n : Nat) (change : Thing → Thing := id) (more : List State := []) : World × Array (Float × Event) :=
  let w := three "each"
  record (walk ++ skills l ++ states more ++ reactions [] ++ mortal ++ script orders) {w with things := (w.things.extract 0 4).map fun t => if t.name == "b" then change t else t} n
private def stats (l : List (String × Float)) (t : Thing) : Thing := {t with stats := l ++ t.stats}

-- A level and a learned skill last. Before the lesson nobody can use the skill.
#guard let fly : Skill := {act "fly" [.hit .target 7] with learned := true}
  let teach := act "teach" [.stat .target "can:fly" 1,.stat .target "level" (.base .target "level" 1 + 1)]
  let (w,l) := free [fly,teach] [order 0.1 2 "fly" (some 1),order 0.3 1 "teach" (some 2),order 0.6 2 "fly" (some 1),order 0.9 1 "teach" (some 2)] 14
  heard l "cannot" "fly>unknown" && health w "a" == 23 && (has w "b").base "level" == 3
-- A copy of a form has the skills and the weakness of the other one, and later its own ones again. A new form lasts and keeps the part of the health.
#guard let l := [act "copy" [.become .user .target ["initiative"]],act "back" [.revert .user],
      act "grow" [.evolve .user {name := "big",mass := 300,stats := [("walk",2)],parts := #[{shape := .capsule 0.6 2}],meters := [("health",⟨60,60,0⟩)]}]]
  let play (o : List (Float × Order)) := (free l o 9 (stats [("can:fly",1),("take:fire",2)])).1
  let w := play [order 0.1 1 "copy" (some 2)]
  let v := play [order 0.1 1 "copy" (some 2),order 0.4 1 "back" (some 1)]
  let u := play [order 0.1 2 "grow" (some 2)]
  w.stat 1 "can:fly" == 1 && w.stat 1 "take:fire" == 2 && w.stat 1 "initiative" == 100 && (has w "a").fact? "form" == some "b" &&
  (has v "a").stats.length == 2 && v.stat 1 "can:fly" == 0 && v.stat 1 "walk" == 5 && (has u "b").mass == 300 && health u "b" == 60 && (has u "b").base "can:fly" == 0
-- A mirror throws back what has the tag and is no hit. The stat `reflect` of the laws does it for hits.
#guard let l := [act "curse" [.give .target "burn" 3] ["light"],act "daze" [.give .target "dazed" 3],act "ray" [.hit .target 8] ["light"]]
  let (w,e) := free l [order 0.1 1 "curse" (some 2),order 0.4 1 "daze" (some 2),order 0.7 1 "ray" (some 2)] 12 (stats [("mirror:light",1),("reflect",0.5)])
  (has w "a").level "burn" == 3 && (has w "b").level "burn" == 0 && (has w "b").level "dazed" == 3 && heard e "reflected" "curse" && health w "a" == 26 && health w "b" == 22
-- A copy can take the body too, and the own body comes back with its feet on the ground.
#guard let l := [act "copy" [.become .user .target [] true],act "back" [.revert .user]]
  let big (t : Thing) : Thing := {t with mass := 400,parts := #[{shape := .box ⟨2,1,3⟩,frame := {at_ := ⟨0.1,0,0⟩},grip := 0.3}],frame := {at_ := ⟨3,0,1.9⟩}}
  let w := (free l [order 0.1 1 "copy" (some 2)] 9 big).1
  let v := (free l [order 0.1 1 "copy" (some 2),order 0.5 1 "back" (some 1)] 14 big).1
  (has w "a").parts == (has w "b").parts && (has w "a").mass == 400 && 1.7 < (has w "a").at_.z &&
  (has v "a").parts == (has (three "each") "a").parts && (has v "a").mass == 70 && ((has v "a").at_.z - 1.1).abs < 0.1
-- Use the last skill of another one.
#guard let l := [act "stab" [.hit .target 5],{name := "ape",does := [.mimic .user (.named "b") (some .whom)]},{name := "echo",does := [.mimic .user (.named "b")]}]
  health (free l [order 0.1 2 "stab" (some 3),order 0.4 1 "echo"] 9).1 "c" == 20 && health (free l [order 0.4 1 "echo"] 9).1 "c" == 30
-- One point is left: because the blow spares, or because the target endures. A figure takes the whole blow, and no state gets past it.
#guard let l := [act "big" [.hit .target 99],act "soft" [.hit .target 99 (spare := true)],act "spoil" [.hit .target 4,.give .target "burn" 3]]
  health (free l [order 0.1 1 "soft" (some 2)] 6).1 "b" == 1 && health (free l [order 0.1 1 "big" (some 2)] 6 (stats [("endure",1)])).1 "b" == 1 &&
      health (free l [order 0.1 1 "big" (some 2)] 6).1 "b" == 0 &&
  let (w,e) := free l [order 0.1 1 "spoil" (some 2),order 0.4 1 "big" (some 2),order 0.7 1 "spoil" (some 2)] 11 fun t => {t with meters := t.meters ++ [("doll",⟨6,6,0⟩)]}
  health w "b" == 26 && (has w "b").level "burn" == 3 && heard e "blocked" "doll"
-- The laws guard skills too: only from the front, and not against a blow that breaks the guard.
#guard let l := [act "stab" [.hit .target 10],act "break" [.hit .target 10 (breaks := true)]]
  let play (verb : String) (heading : Float) := health (free l [order 0.3 1 verb (some 2)] 8 fun t => {stats [("guard",0.5)] t with frame := upright t.at_ heading}).1 "b"
  play "stab" 180 == 25 && play "stab" 0 == 20 && play "break" 180 == 20
-- Nothing works under a blank stat, and a card can lend a skill to another one.
#guard let ring : Reaction := {on := "hit",role := .whom,does := [.hit .target 1]}
  let w (x : List (String × Float)) : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0 x],tick := 1/10}
  let play (r : Reaction) (x : List (String × Float)) := health (run (walk ++ skills [cut] ++ reactions [{r with if_ := ~~~(.says "echo"),does := [.hit .target 1 "echo"]}] ++
      script [order 0.1 1 "cut" (some 2),order 0.1 2 "cut" (some 1)]) (w x) 6) "a"
  play ring [] == 19 && play ring [("blank",1)] == 30 && play {ring with firm := true} [("blank",1)] == 29 && play ring [("bar:cut",1)] == 29
#guard let spit : Skill := {name := "spit",card := some (.mine "field" &&& .has .it "can:spit"),target := some (.foe .user .it &&& .body .it),does := [.hit .target 2]}
  let lend : State := {name := "lent",on := "turned",stats := [("can:spit",1,1)]}
  let w (x : Float) : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0,card "toad" 1 "field" (meters := [("lent",⟨x,9,0⟩)])],tick := 1/10}
  let play (x : Float) := health (run (walk ++ states [lend] ++ skills [spit] ++ script [order 0.2 1 "spit" (some 2)]) (w x) 6) "b"
  play 1 == 28 && play 0 == 30

-- A hit at a weak place gives one more turn, and only one turn for each hit.
#guard let burnt : Skill := {cut with name := "burnt",does := [.hit .target 5 "fire",.if_ (.le 1.5 (.takes .target "fire")) [.again .user] []]}
  let play (weak_ : Float) := kinds (record (walk ++ turns ++ skills [burnt] ++ script [order 0.3 1 "burnt" (some 2),order 1.4 1 "pass",order 1.9 2 "pass"])
    (let w := three "each"; {w with things := w.things.modify 2 (stats [("take:fire",weak_)])}) 24).2 "turn"
  (play 2).take 4 == [1,1,2,3] && (play 1).take 3 == [1,2,3]
-- A side shares its acts. A hit at a weak place gives half an act back.
#guard let hit : Skill := {cut with does := [.hit .target 1 "fire",.if_ (.le 1.5 (.takes .target "fire")) [.fill (.one (.scene .user)) "acts" 0.5] []],costs := [.meter (.scene .user) "acts" 1]}
  let play (weak_ : Float) := (kinds (record (walk ++ turns ++ skills [hit] ++ script ((List.range 9).map fun k => order (0.3 + 0.5*k.toFloat) 1 "cut" (some 2)))
    (let w := three "sides" [("pool",1),("more",1)]; {w with things := w.things.modify 2 (stats [("take:fire",weak_)])}) 40).2 "used").length
  play 1 == 2 && play 2 == 3
-- A reaction to a hit works before the next turn begins.
#guard let back : Reaction := {on := "hit",role := .whom,if_ := ~~~(.says "echo"),does := [.hit .target 3 "echo"]}
  let (w,l) := record (walk ++ turns ++ skills [cut] ++ reactions [back] ++ script [order 0.3 1 "cut" (some 2)]) (three "each") 12
  let time (kind : String) (who : Id) := ((l.find? fun (_,e) => e.kind == kind && e.who == some who).map (·.1)).getD 99
  health w "a" == 27 && time "hit" 2 ≤ time "turn" 2

-- Lanes are things, and a unit is in a lane by its tie `room`. A lane is full, and units strike only in their own lane.
#guard let lane (k : Float) (slots : Float) : Thing := {name := s!"lane {k.toUInt8}",kind := "lane",stats := [("lane",k),("slots",slots)]}
  let open_ : Test := .kind .it "lane" &&& .le (.into .it "room" .yes + 1) (.stat .it "slots")
  let put : Skill := {name := "put",card := some (.mine "hand"),target := some open_,does := [.tie .this .target "room"],into := "field"}
  let bite : Skill := {name := "bite",card := some (.mine "field"),target := some (.foe .user .it &&& .same (.tied .it "room") (.tied .this "room")),does := [.hit .target 2]}
  let w : World := {tick := 1/10,things := #[player "p" "x",player "q" "y",lane 1 1,lane 2 2,card "a" 0 "hand" (side := "x"),card "b" 0 "hand" (side := "x"),
    {card "c" 1 "field" [] [("health",⟨5,5,0⟩)] "y" with ties := [(1,"owner",1),(3,"room",1)]}]}
  let (w,l) := record (skills [put,bite] ++ script [(0.1,{who := 0,verb := "put",target := some 2,what := "4"}),(0.4,{who := 0,verb := "put",target := some 2,what := "5"}),
    (0.7,{who := 0,verb := "put",target := some 3,what := "5"}),(1.0,{who := 0,verb := "bite",target := some 6,what := "4"}),(1.3,{who := 0,verb := "bite",target := some 6,what := "5"})]) w 18
  heard l "cannot" "put>target" && heard l "cannot" "bite>target" && health w "c" == 3 && (has w "b").tie 3 "room" == 1

-- All results with their chances: two dice, a chance to hit, and the guard of the target.
#guard let w : World := World.ready {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0]}
  let lost (s : Skill) := (s.chances w {who := 1,verb := s.name,target := some 2} fun v => 30 - health v "b").getD []
  let near (a b : Float) : Bool := (a - b).abs < 1e-9
  let dice := lost (act "dice" [.hit .target (.die 6 + .die 6)])
  let miss := lost (act "miss" [.roll 0.25 [.hit .target (.die 2)] []])
  dice.length == 11 && dice.any (fun (p,x) => x == 7 && near p (1/6)) && near ((dice.map (·.1)).foldl (·+·) 0) 1 && miss.map (·.2) == [0,1,2] &&
      (miss.zip [0.75,0.125,0.125]).all fun (a,b) => near a.1 b
-- Too many ways give no answer in place of a wrong one, and a refused order has no result.
#guard let w : World := World.ready {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0]}
  ((act "many" [.hit .target (.die 20 * .die 20 * .die 20 * .die 20)]).chances w {who := 1,verb := "many",target := some 2} (health · "b")).isNone &&
  (act "none" []).chances w {who := 1,verb := "none",target := some 9} (health · "b") == some []

/-! ## Answers outside of turns, and long chains -/

-- In a world that runs on, somebody with the stat `answers` can stop a bolt. Nobody else is asked, and the others can walk meanwhile.
private def street (orders : List (Float × Order)) : World × Array (Float × Event) :=
  let caller (t : Thing) : Thing := {t with meters := t.meters ++ [("mana",⟨9,9,0⟩)],stats := ("answers",1) :: t.stats}
  record (walk ++ turns ++ skills [bolt,nope] ++ script orders)
    {things := #[caller (person "p" "x" 0 0),caller (person "q" "y" 5 0),person "c" "" 0 9,floor,mine "bolt" "hand",card "nope" 1 "hand"],tick := 1/10} 40
#guard let (w,l) := street ([order 0.2 0 "bolt" (some 1),order 0.6 0 "pass",order 0.9 1 "pass",order 1.2 0 "pass"] ++ (List.range 30).map fun k => (k.toFloat/10,
      {who := 2,verb := "go",aim := ⟨1,0,0⟩}))
  health w "q" == 25 && 5 < (has w "c").at_.x && !(kinds l "turn").contains 2
#guard let (w,l) := street [order 0.2 0 "bolt" (some 1),order 0.6 0 "pass",order 0.9 1 "nope" (some 6),order 1.3 0 "pass",order 1.6 1 "pass",order 2.3 0 "pass",order 2.6 1 "pass",order 2.9 0 "pass"]
  health w "q" == 30 && heard l "denied" "bolt"
-- A text can ask players, and all skills that answer work then. Without a question the answer is not possible.
#guard let call : Skill := {name := "call",does := [.ask (.all (.foe .user .it &&& .body .it))]}
  let yes : Skill := {name := "yes",fast := 1,does := [.fill .user "health" (-4)]}
  let (w,l) := record (walk ++ turns ++ skills [call,yes] ++ script [order 0.3 1 "call",order 0.9 2 "yes",order 1.5 3 "pass",order 2 2 "pass"]) (three "each") 30
  health w "b" == 26 && (kinds l "asks").contains 3 && heard l "settled"
-- Take a card: the new owner holds it, and the old one does not.
#guard let steal : Skill := {name := "steal",target := some (.zone .it "field" &&& .foe .user .it),does := [.seize .target]}
  let w := run (skills [steal] ++ script [order 0.1 0 "steal" (some 2)]) {things := #[player "p" "x",player "q" "y",card "u" 1 "field" (side := "y")],tick := 1/10} 6
  inZone w 0 "field" == 1 && inZone w 1 "field" == 0 && (has w "u").side == "x"
-- Links and scenes of answers are used again: twenty chains need the things of the first one.
#guard let zap : Skill := {name := "zap",target := some (.foe .user .it &&& .here .it),does := [.hit .target 0],open_ := true}
  let both : Rule Unit := .of "both" fun w => #[0,1].flatMap fun i => if (w.thing? i).any (choosing w i) then #[.order (if i == 0 &&
      (sceneOf w 0) == some 2 then {who := 0,verb := "zap",target := some 1} else {who := i,verb := "pass"})] else #[]
  let (w,l) := record (turns ++ skills [zap] ++ both) {things := #[player "p" "x",player "q" "y",scene "each" [0,1]],tick := 1/10} 600
  20 < (kinds l "settled").length && w.things.size == 5 && 20 ≤ (kinds l "hit").length

/-! ## Questions, lines and closed ways -/

private def answer_ (t : Float) (who : Id) (what : String) (amount : Float := 0) : Float × Order := (t,{who,verb := "answer",what,amount})
/-- Draw a card. Then the user lays down a card of the choice, and the target loses 3 health. -/
private def pact : Skill := {
  name := "pact",target := some (.foe .user .it &&& .here .it),does := [.draw .user],asks := [(1,{fits := some (.mine "hand")})],then_ := [[.move .answers "grave",.hit .target 3]]}
private def room_ (l : List Skill) (cards : List Thing) (orders : List (Float × Order)) (n : Nat := 30) (more : List Reaction := []) (mode : String := "each") : World × Array (Float × Event) :=
  record (turns ++ skills l ++ reactions more ++ script orders) {table cards with things := #[player "p" "x",player "q" "y",scene mode [0,1]] ++ cards.toArray} n
-- The text waits for the choice, also the one of a card that it has just drawn. Nobody else has the turn meanwhile, and a wrong choice does nothing.
#guard let cards := [mine "a" "hand",mine "b" "deck",card "c" 1 "hand"]
  let (w,l) := room_ [pact] cards [order 0.3 0 "pact" (some 1),answer_ 1 0 "5",answer_ 1.3 0 "4,3",answer_ 1.6 0 "4"]
  let (v,e) := room_ [pact] cards [order 0.3 0 "pact" (some 1)]
  inZone w 0 "hand" == 1 && (pile w 0 "grave") == #[4] && health w "q" == 17 && ((l.filter fun (_,e) => e.what == "answer>target").size == 2) && (kinds l "turn") == [0,1] &&
  (v.heads.any fun i => 0 < v.stat i "asked") && kinds e "turn" == [0] && health v "q" == 20
-- With one card there is nothing to ask. Somebody else can be asked, and a word can be the answer.
#guard let (w,l) := room_ [pact] [mine "a" "hand"] [order 0.3 0 "pact" (some 1)]; inZone w 0 "grave" == 1 && health w "q" == 17 && !heard l "asks"
#guard let rob : Skill := {
      name := "rob",target := some (.foe .user .it &&& .here .it),does := [.move .answers "grave"],asks := [(0,{who := .target,fits := some (.zone .it "hand" &&& .same (.owner .it) .target)})]}
  let half : Skill := {name := "half",does := [.if_ (.le 1 .word) [.fill .user "health" (-5)] [.fill .user "health" (-1)]],asks := [(0,{words := ["one","two"]})]}
  let cards := [card "a" 1 "hand",card "b" 1 "hand"]
  let (w,l) := room_ [rob] cards [order 0.3 0 "rob" (some 1),answer_ 0.9 0 "3",answer_ 1.2 1 "4"]
  let word (n : Float) := health (room_ [half] [] [order 0.3 0 "half",answer_ 0.9 0 "" n]).1 "p"
  (pile w 1 "grave") == #[4] && kinds l "asks" == [1] && word 0 == 19 && word 1 == 15 && word 2 == 20
-- A question with a limit of time answers itself in a world that runs on.
#guard let call : Skill := {name := "call",does := [.hit .answers 4],asks := [(0,{fits := some (.foe .user .it &&& .body .it),within := 1})]}
  let w (n : Nat) := (free [call] [order 0.1 1 "call"] n).1
  health (w 9) "b" == 30 && health (w 16) "b" == 26 && health (w 16) "c" == 30

-- Two triggers of one event wait in a line, and their owner orders them. Here 3 points double to 6, before or after one more.
#guard let score (x : Num) : List Act := [.fill (.one (.named "p")) "score" x]
  let l : List Skill := [{name := "go",does := []},{name := "plus",does := score 1},{name := "double",does := score (.level (.named "p") "score")}]
  let starts (s : String) : Reaction := {on := "used",if_ := .says "go",does := [.queue .user s]}
  let play (o : List (Float × Order)) :=
    let p := {player "p" "x" with meters := [("health",⟨20,20,0⟩),("score",⟨3,99,0⟩)]}
    record (turns ++ skills l ++ reactions [starts "plus",starts "double"] ++ script ([order 0.3 0 "go"] ++ o)) {things := #[p,player "q" "y",scene "each" [0,1]],tick := 1/10} 30
  let points (o : List (Float × Order)) := (has (play o).1 "p").level "score"
  let (_,e) := play [answer_ 1 0 "4,3"]
  points [answer_ 1 0 "3,4"] == 8 && points [answer_ 1 0 "4,3"] == 7 && points [answer_ 1 0 "4"] == 7 && points [] == 3 && points [answer_ 1 1 "3,4"] == 3 && kinds e "turn" == [0,1]
-- A trigger joins the chain: the other player can answer it. Nobody can answer a skill with `hush`.
#guard let wake_ (hush : Bool) : Skill := {name := "roar",does := [.hit (.all (.foe .user .it &&& .here .it)) 4],open_ := true,hush}
  let no : Skill := {name := "no",fast := 1,target := some (.kind .it "link"),does := [.deny .target]}
  let roar : Reaction := {on := "turn",bearer := .name .it "p",does := [.queue .user "roar"]}
  let play (hush : Bool) (o : List (Float × Order)) := room_ [wake_ hush,no] [] o 40 [roar]
  let pass (l : List Nat) : List (Float × Order) := (List.range 25).flatMap fun k => if k < 20 then [] else l.map fun i => (k.toFloat/10,{who := i,verb := "pass"})
  let (w,l) := play false (pass [0,1])
  let (v,e) := play false (order 1 1 "no" (some 3) :: pass [0,1])
  health w "q" == 16 && heard l "linked" "roar" && health v "q" == 20 && heard e "denied" "roar" && heard (play true [order 1 1 "no" (some 3)]).2 "cannot" "no>slow"
-- An answer can turn a link to somebody else.
#guard let zap : Skill := {name := "zap",target := some (.here .it),does := [.hit .target 5],open_ := true}
  let bend : Skill := {name := "bend",fast := 1,target := some (.kind .it "link"),does := [.retarget .target (.one (.owner .target))]}
  let (w,_) := room_ [zap,bend] [] ([order 0.3 0 "zap" (some 1),order 0.8 1 "bend" (some 3)] ++ (List.range 30).flatMap fun k => [0,1].map fun i => (1.2 + k.toFloat/10,{who := i,verb := "pass"})) 50
  health w "q" == 20 && health w "p" == 15

-- One more turn in the modes without an order of seats.
#guard let more : Skill := {name := "more",does := [.again .user]}
  let w := three "live"
  let times (s : String) := ((record (walk ++ turns ++ skills [more,{more with name := "rest",does := []}] ++ script [order 1.3 1 s])
    w 20).2.filter fun (_,e) => e.kind == "turn" && e.who == some 1).size
  times "more" == 2 && times "rest" == 1
#guard let more : Skill := {name := "more",does := [.again .user]}
  let play (s : String) := record (walk ++ turns ++ skills [more,cut,{more with name := "rest",does := []}] ++
    script [order 0.3 1 s,order 0.4 2 "pass",order 0.5 3 "pass",order 2.5 1 "cut" (some 2)]) (three "together") 45
  health (play "more").1 "b" == 20 && (kinds (play "more").2 "turned") != [] && (has (play "more").1 "scene").level "round" == 2 && health (play "rest").1 "b" == 30

-- A closed way, another way for a card, and a card that goes back to its first owner.
#guard let out_ : Skill := {name := "out",target := some (.zone .it "field"),does := [.move .target "grave"]}
  let play (owner : List (String × Float)) (fact : List (String × String)) :=
    let p := {player "p" "x" with stats := owner}
    let c := {mine "u" "field" with facts := ("zone","field") :: fact}
    record (skills [out_,{name := "deal",does := [.draw .user 2]}] ++ script [order 0.1 0 "out" (some 1),order 0.4 0 "deal"]) {things := #[p,c,mine "a" "deck"],tick := 1/10} 8
  inZone (play [] []).1 0 "grave" == 1 && inZone (play [("bar:field>",1)] []).1 0 "field" == 1 && heard (play [("bar:field>",1)] []).2 "kept" "field>grave" &&
  inZone (play [] [("instead:grave","exile")]).1 0 "exile" == 1 && inZone (play [] []).1 0 "hand" == 1 && inZone (play [("bar:>hand",1)] []).1 0 "hand" == 0
#guard let steal (l : List Act) : Skill := {name := "steal",target := some (.zone .it "field"),does := [.seize .target],then_ := [l]}
  let play (l : List Act) := run (skills [steal l] ++ script [order 0.1 0 "steal" (some 2)]) {things := #[player "p" "x",player "q" "y",card "u" 1 "field" (side := "y")],tick := 1/10} 9
  inZone (play []) 0 "field" == 1 && inZone (play [.move .target "hand"]) 1 "hand" == 1 && (has (play [.move .target "hand"]) "u").side == "y" && inZone (play [.release .target]) 1 "field" == 1
-- Destruction: a safe thing stays, and another one pays with a point.
#guard let l := [act "end" [.destroy .target]]
  let play (x : List (String × Float)) (save : Float) := free l [order 0.1 1 "end" (some 2)] 6 fun t => {stats x t with meters := t.meters ++ [("save",⟨save,9,0⟩)]}
  ((play [] 0).1.find? "b").isNone && health (play [("sturdy",1)] 0).1 "b" == 30 && health (play [] 1).1 "b" == 30 && (has (play [] 1).1 "b").level "save" == 0
-- New ends of a meter, a rest for the last skill, a word that takes all bad states, and a state that goes with its giver.
#guard let l := [act "grow" [.limit .target "health" none (some 50),.fill .target "health" 15],act "stab" [.hit .target 5],act "seal" [.cool .target 3],
      act "wash" [.event "cleanse" none (some .target) 0 "bad"]]
  let bad : State := {name := "burn",tags := ["bad"],on := ""}
  let good : State := {name := "calm",on := "",bound := true}
  let with_ (t : Thing) : Thing := {t with meters := t.meters ++ [("burn",⟨3,9,0⟩),("calm",⟨3,9,0⟩)],ties := [(3,"calm",1)]}
  health (free l [order 0.1 1 "grow" (some 2)] 6).1 "b" == 45 &&
  heard (free l [order 0.1 2 "stab" (some 1),order 0.4 1 "seal" (some 2),order 0.8 2 "stab" (some 1)] 12).2 "cannot" "stab>cool" &&
  (let w := (free l [order 0.1 1 "wash" (some 2)] 8 with_ [bad,good]).1; (has w "b").level "burn" == 0 && (has w "b").level "calm" == 3) &&
  (has (free (act "kill" [.destroy .target] :: l) [order 0.1 1 "kill" (some 3)] 9 with_ [bad,good]).1 "b").level "calm" == 0
-- A factor on what a thing gains does not touch a loss, and a thing that is free of a tag keeps the states without it.
#guard let l := [act "grow" [.fill .target "health" (-10),.fill .target "health" 5]]
  let of (x : Float) := health (free l [order 0.1 1 "grow" (some 2)] 6 fun t => {stats [("more:health",x)] t with meters := [("health",⟨15,30,0⟩)]}).1 "b"
  of 0 == 5 && of 1 == 10 && of 3 == 20
#guard let w (x : Float) := (free [] [] 4 (fun t => {stats [("free:bad",x)] t with meters := t.meters ++ [("burn",⟨3,9,0⟩),("calm",⟨3,9,0⟩)]})
      [{name := "burn",tags := ["bad"],on := ""},{name := "calm",on := ""}]).1
  (has (w 1) "b").level "burn" == 0 && (has (w 1) "b").level "calm" == 3 && (has (w 0) "b").level "burn" == 3
-- Chances: a number from a list, hits again and again, different names, and a reward with weights.
#guard let w : World := World.ready {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0,card "r" 1 "stock" [("weight",1)],card "s" 1 "stock" [("weight",3)],card "s" 1 "stock" [("weight",0)]]}
  let of (l : List Act) (read : World → Float) := ((act "x" l).chances w {who := 1,verb := "x",target := some 2} read).getD []
  of [.times (.among [2,2,3]) [.hit .target 2]] (30 - health · "b") == [(2/3,4),(1/3,6)] && of [.fill .target "health" (-Num.names (.zone .it "stock"))] (health · "b") == [(1,28)] &&
  of [.move (.lots 1 (.stat .it "weight") (.zone .it "stock")) "hand"] (fun w => (inZone w 1 "hand").toFloat + if zoneOf (w.things.getD 3 default) == "hand" then 10 else 0) == [(0.75,1),(0.25,11)] &&
  of [.move (.lots 3 (.stat .it "weight") (.zone .it "stock")) "hand"] (fun w => (inZone w 1 "hand").toFloat) == [(1,2)]

-- A computer player answers questions and orders lines too.
#guard let book := [pact,{name := "plus",does := [.fill .user "health" (-1)],open_ := false}]
  let m (i : Nat) : Mind (Array Sealed × Unit) := {game := turns ++ skills book,moves := Skill.menu book,tries := i,score := Skill.worth book}
  let cards := (List.range 6).flatMap fun k => [card s!"c{k}" 0 (if k < 2 then "hand" else "deck"),card s!"d{k}" 1 (if k < 2 then "hand" else "deck")]
  let t (k : Nat) (t : Thing) : Thing := if k < 2 then {t with facts := ("mind","m") :: t.facts} else t
  let w := table cards
  let (_,l) := record (turns ++ skills book ++ minds "m" (m 6)) {w with things := w.things.mapIdx t} 100
  3 ≤ (kinds l "answered").length && (kinds l "answered").contains 0 && (kinds l "answered").contains 1 && !heard l "cannot"

/-! ## A save, a fight in parts, chance in a cost, levels and disguise -/

/-- The players of the tests: the first order, the given answers to questions, and a pass everywhere else. -/
private def bot (first : Order) (answer : World → Id → Option Order) : Rule Unit := .of "bot" fun w => #[0,1].filterMap fun i =>
  if (w.thing? i).any (choosing w i) then some (.order <|
    if (Skill.question? w i).isSome then (answer w i).getD {who := i,verb := "nothing"} else if i == 0 && w.things.size == 6 && w.time < 1 then first else {who := i,verb := "pass"}) else none
-- The owner decides whether a card of the hand saves the unit. The text of the attacker waits. Without a card nobody is asked.
#guard let l : List Skill := [{name := "end",target := some (.zone .it "field"),does := [.destroy .target],then_ := [[.fill .user "mana" 2]]},
    {name := "shelter",costs := [.cards (.mine "hand")],does := []}]
  let play (hand : Bool) (o : List (Float × Order)) :=
    room_ l ([{card "u" 1 "field" with facts := [("zone","field"),("save","shelter")]}] ++ if hand then [card "c" 1 "hand"] else []) (order 0.3 0 "end" (some 3) :: o)
  let (w,l) := play true [answer_ 1 1 ""]
  let (v,e) := play true [answer_ 1 1 "" 1]
  let (x,_) := play true []
  let (y,f) := play false []
  inZone w 1 "field" == 1 && inZone w 1 "grave" == 1 && heard l "rescued" "shelter" && !heard l "destroyed" && (has w "p").level "mana" == 5 &&
  inZone v 1 "hand" == 1 && inZone v 1 "grave" == 1 && heard e "destroyed" && (has v "p").level "mana" == 5 &&
  inZone x 1 "field" == 1 && (has x "p").level "mana" == 3 && kinds l "asks" == [1] && inZone y 1 "grave" == 1 && !heard f "asks"

private def unit (name : String) (owner : Id) (force health : Float) (stats : List (String × Float) := []) : Thing := card name owner "field" (("force",force) :: stats) [("health",⟨health,health,0⟩)]
/-- `a` attacks the player `q`, who has `b` and `c`. -/
private def brawl (blocks sorted : String) (more : List Reaction := []) (stats : List (String × Float) := []) (extra : Rule Unit := .of "no" fun _ => #[]) (idle : Float := 0) : World × Array (Float × Event) :=
  let say (_ : World) (i : Id) : Option Order := some {who := i,verb := "answer",what := if i == 1 then blocks else sorted}
  record (turns ++ skills [.fight,{name := "halt",fast := 1,target := some (.kind .it "link"),does := [.deny .target]}] ++ reactions more ++ extra ++
    bot {who := 0,verb := "fight",target := some 1,what := "3"} say)
    {things := #[player "p" "x",player "q" "y",scene "each" [0,1],unit "a" 0 5 5 stats,unit "b" 1 2 2 [("bar:block",idle)],unit "c" 1 2 4],tick := 1/10} 90
private def left (w : World) : List Float := ["q","a","b","c"].map (health w)
-- Nobody, one or both block, and the order of the attacker decides who falls. With `pierce` the rest goes through.
#guard left (brawl "" "").1 == [15,5,2,4] && left (brawl "4" "").1 == [20,3,0,4] && left (brawl "4,5" "4,5").1 == [20,1,0,1] && left (brawl "4,5" "5,4").1 == [20,1,1,0]
#guard left (brawl "4" "" [] [("pierce",1)]).1 == [17,3,0,4] && left (brawl "3" "").1 == [20,5,2,4]
#guard left (brawl "4" "" (idle := 1)).1 == [20,5,2,4] && left (brawl "5" "" (idle := 1)).1 == [20,3,2,0]
-- A reaction works at the beginning of the count and not after it. An answer can stop the fight.
#guard let grow (on : String) : Reaction := {on,bearer := .name .it "a",role := .any,does := [.stat (.one (.named "a")) "force" 9]}
  (left (brawl "" "" [grow "count"]).1).head? == some 11 && (left (brawl "" "" [grow "after"]).1).head? == some 15
#guard let (_,l) := brawl "4" ""
  let at_ (k : String) := (l.toList.find? fun (_,e) => e.kind == k).elim 0 (·.1)
  0 < at_ "before" && at_ "before" < at_ "asks" && at_ "asks" < at_ "count" && at_ "count" < at_ "hit" && at_ "hit" ≤ at_ "after"
#guard let stop : Rule Unit := .of "stop" fun w => match (Skill.links w)[0]? with
    | some k => if (w.thing? 1).any (choosing w 1) then #[.order {who := 1,verb := "halt",target := some k}] else #[]
    | none => #[]
  let (w,l) := brawl "" "" [] [] stop
  left w == [20,5,2,4] && heard l "denied" "fight" && !heard l "count"
-- In a world without turns the parts follow each other by themselves.
#guard let blow : Skill := {name := "blow",target := some (.body .it),parts := [(0,"raise"),(1,"land")],does := [.hit .target 1],then_ := [[.hit .target 2]]}
  let (w,l) := free [blow] [order 0.1 1 "blow" (some 2)] 12
  health w "b" == 27 && heard l "raise" "blow" && heard l "land" "blow"

-- Chance takes the card of a cost, and the name that the player gives does not matter.
#guard let pay : Skill := {name := "pay",costs := [.cards (.mine "hand") (lot := true)],does := []}
  let gone (seed : Nat) (what : String) := (pile (record (skills [pay] ++ script [(0.1,{who := 0,verb := "pay",what})])
    {table ((List.range 4).map fun k => mine s!"c{k}" "hand") with seed} 4).1 0 "grave").toList
  let l := (List.range 20).map (gone · "")
  l.all (·.length == 1) && l.eraseDups.length == 4 && l == (List.range 20).map (gone · "//4")

-- Stats by level: between two rows, above the last one, with a gift on top, and by a good.
#guard let g : Growth := {rows := [("force",[(1,2),(3,6)]),("most:health",[(1,30),(5,50)])]}
  let l := [act "up" [.stat .target "level" (.base .target "level" + 1)],act "gift" [.stat .target "force" (.base .target "force" + 10)]]
  let play (o : List String) := (record (skills l ++ growth [g] ++ script (o.zipIdx.map fun (s,k) => order (0.25 + k.toFloat/2) 0 s (some 1)))
    {things := #[player "p" "x",person "b" "x" 3 0 [("level",1)],player "q" "y" [("level",2)]],tick := 1/10} 30).1
  let of (o : List String) := let t := has (play o) "b"; (t.base "force",t.level "health",((t.meter? "health").map (·.most)).getD 0)
  of [] == (2,30,30) && of ["up"] == (4,35,35) && of ["gift","up"] == (14,35,35) && of ["up","up","up"] == (6,45,45) && (has (play []) "q").base "force" == 4
-- A fall of a stage becomes a rise.
#guard let of (l : List (String × Float)) := (has (free [act "sink" [.give .target "nerve" (-1) 6 (-6)]]
      [order 0.1 1 "sink" (some 2)] 6 fun t => {stats l t with meters := [("nerve",⟨0,6,-6⟩)]}).1 "b").level "nerve"
  of [] == -1 && of [("bend:nerve",-1)] == 1 && of [("bend:nerve",2)] == -2 && of [("firm:nerve",1),("bend:nerve",-1)] == 1 && of [("firm:nerve",1)] == 0

-- Others see the guise, and friends and keen eyes see the truth. The part of the health that is left stays true.
#guard let wolf (guise : String) : Thing := {person "wolf" "y" 3 0 [("force",9)] [("guise",guise)] with meters := [("health",⟨15,30,0⟩)]}
  let w (guise : String) (keen : Float) : World := World.ready {things := #[floor,person "a" "x" 0 0 [("keen",keen)],wolf guise,person "c" "y" 9 0,
    {card "lamb" 0 "away" [("force",1)] with meters := [("health",⟨8,8,0⟩)]}]}
  let of (w : World) (i : Id) := ((veil w i (.ofSeed 1)).thing? 2).map fun t => (t.name,t.base "force",t.level "health",t.fact? "guise")
  of (w "lamb" 0) 1 == some ("lamb",1,4,none) && of (w "lamb" 0) 3 == some ("wolf",9,15,some "lamb") && of (w "lamb" 0) 2 == some ("wolf",9,15,some "lamb") &&
  of (w "lamb" 1) 1 == some ("wolf",9,15,some "lamb") && of (w "" 0) 1 == some ("wolf",9,15,some "") && of (w "nobody" 0) 1 == some ("wolf",9,15,some "nobody")

/-! ## Decks -/

private def zap : Skill := {name := "zap",card := some (.name .it "zap" &&& .mine "hand"),target := some (.foe .user .it &&& .here .it),does := [.hit .target 7],into := "grave"}
/-- Decks of names. Each turn gives a card, and everybody plays the first card that works. -/
private def bout : Bout (List String) (((Array Sealed × Unit) × Unit) × Unit) where
  game := turns ++ skills [zap] ++ reactions [{on := "turn",does := [.draw .user]}] ++ Rule.of "first" fun w => #[0,1].filterMap fun i =>
    if (w.thing? i).any (choosing w i) then some (.order (((zap.orders w i)[0]?).getD {who := i,verb := "pass"})) else none
  build a b first dice :=
    let of (i : Id) (l : List String) := deal i (l.map fun n => mine n "deck") 2 (Lab.Dice.ofSeed ((dice.roll 1000000).1 + i))
    {table (of 0 a ++ of 1 b) with things := (table (of 0 a ++ of 1 b)).things.modify 2 fun _ => scene "each" (if first then [0,1] else [1,0])}
  won w := if health w "q" ≤ 0 then some true else if health w "p" ≤ 0 then some false else none
  ticks := 200
#guard let d (n : Nat) : List String := List.replicate n "zap" ++ List.replicate (12-n) "stone"
  let t := bout.table #[d 12,d 5,d 0] 10
  t.rate 0 2 == 1 && t.rate 1 2 == 1 && 1/2 < t.rate 0 1 && t.rate 2 0 == 0 && t.thin 10 == [] && t.thin 11 != [] && t.reports.all (0 < ·.steps) &&
  ((t.rows.headD default).2.countP (·.began)) == 5 && Lab.openers ((List.range 6).map fun k => bout.play (d 12) (d 12) (k%2 == 0) (.ofSeed k)) == 1
-- A side deck turns a match. A change without its card does nothing.
#guard let play (a b : List Nat) (first : Bool) (_ : Lab.Dice) : Result := {won := if a.sum == b.sum then none else some (b.sum < a.sum),began := first}
  let a : Kit Nat := {deck := [1,1,1],side := [9],plan := fun foe k _ => if foe.contains 2 then [(1,9),(1,9)] else if k == 1 then [(7,9)] else []}
  let b : Kit Nat := {deck := [2,2,2]}
  let s := a.series b 3 play (.ofSeed 0)
  s.won == some true && s.games.map (·.won) == [some false,some true,some true] && s.games.map (·.began) == [true,true,false] && a.swap [(1,9),(1,9)] == [9,1,1] &&
  ({a with plan := fun _ _ _ => [(7,9)]}.series b 3 play (.ofSeed 0)).won == some false
-- The chance of a hand, against all hands one by one. A card that fits both needs counts once.
#guard let deck := ["a","a","b","c","ab","c","c","b"]
  let needs : List (Nat × (String → Bool)) := [(1,fun s => s == "a" || s == "ab"),(1,fun s => s == "b" || s == "ab")]
  let all := Deck.hands deck 3
  opening deck 3 (meets needs) == (all.countP (meets needs) : Rat)/all.length && meets needs ["a","b"] && !meets needs ["ab","c"] && meets needs ["ab","a"] && opening deck 9 (meets needs) == 0
#guard let has_ (l : List String) := l.contains "a"
  let deck := ["a","b","b","b"]
  opening deck 1 has_ == 1/4 && opening deck 1 has_ (·.filter (· == "a")) == 1/2 && opening deck 1 has_ (later := 1) == 1/2 && opening deck 1 has_ (·.filter (· == "a")) 1 == 2/3
-- Cards that are turned up until one stops them, also over a new deck. The rule for texts gives the same share.
#guard (turned 2 ⟨3,1,0,0⟩).map (fun (k,_,c) => (k,c)) == [(2,1/2),(0,1/4),(0,1/4)] && turnedSum [2] ⟨1,0,0,1⟩ == [(0,1)] && turnedSum [2] ⟨1,0,0,0⟩ == [(1,1)] &&
  turnedSum [1,1] ⟨1,1,0,0⟩ == [(1,1)] && turnedSum [1,1,1] ⟨1,1,0,0⟩ == [(1,1/2),(2,1/2)] && turnedSum [1,1,1] ⟨2,1,0,0⟩ == [(2,1)] &&
  ((turnedSum [3,2,4] ⟨9,3,5,1⟩ true).map (·.2)).sum == 1
#guard let flip : Skill := {name := "flip",does := [.turnUp .user 2 (.name .it "stop") "air" "grave",.if_ (.yes) [] []]}
  let w (seed : Nat) := (record (skills [flip] ++ script [order 0.1 0 "flip"]) {table (deal 0 (["x","x","x","stop"].map (mine · "deck")) 0 (.ofSeed seed)) with tick := 1/10} 5)
  let n := (List.range 400).countP fun s => !heard (w s).2 "stopped"
  170 < n && n < 230

/-! ## The text of a card -/

#guard ({zap with costs := [.meter .user "mana" 2],cool := 1.5} : Skill).write ==
  "zap. Played with a card for which (it has the name 'zap' and (the owner of it is the same as the owner of you and it lies in the hand)). \
  Costs 2 mana of you. Targets 1 to 1 things for which (it is an enemy of you and it is in play). the target takes 7 harm. Then wait for 1.5 seconds. The card goes to the grave."
-- Skills that do something else have another text, and a part without words is found.
#guard let l : List Act := [.hit .target 5,.hit .target 6,.hit .user 5,.hit .target 5 "fire",.hit .target 5 (breaks := true),.hit .target 5 (spare := true),.hit .target 5 (round := true),
    .hit .target 5 (knock := 3),
    .hit .target 5 (lift := 3),.hit .target .given,.split .targets 5,.split .targets 5 (rest := some .user),
    .fill .target "health" 5,.give .target "health" 5,.give .target "health" 5 9,.cure .target "health",.destroy .target,.remove .target,
    .move .target "deck",.move .target "deck" false,.move .target "deck" true (some "all"),
    .draw .user 1,.draw .user 1 (refill := some "grave"),.draw (.owner .target) 1,.roll 0.5 [.again .user] [],.roll 0.5 [] [.again .user],
    .if_ (.holds .user "mana") [.again .user] [],.if_ (~~~.holds .user "mana") [.again .user] [],.each .targets [.hit .target 5],
    .times 2 [.hit .target 5],.later 2 [.hit .target 5],.become .user .target,.become .user .target [] true,
    .hurry .user,.hurry .user false,.seize .target,.release .target,.deny .target,.queue .user "zap",.use .user "zap",.stat .target "force" 5,.mark .target "force" 5]
  let texts := l.map fun a => ({name := "x",does := [a]} : Skill).write
  let more := [{zap with open_ := true},{zap with fast := 1},{zap with hush := true},{zap with reach := 3},{zap with windup := 1},{zap with targets := (1,2)},
      {zap with into := "deck"},{zap with parts := [(0,"before")]},
    {zap with asks := [(0,{words := ["a","b"]})]},{zap with then_ := [[.again .user]]},zap].map Skill.write
  texts.eraseDups.length == l.length && more.eraseDups.length == more.length && Skill.unwritten [zap,{zap with name := "odd",does := [.run fun _ _ _ => #[]]}] == ["odd"]
#guard (Skill.write zap fun s => if s == "hand" then "fan" else s) != zap.write && burn.write != {burn with falls := 2}.write &&
  ({on := "hit",does := [.again .user]} : Reaction).write == "When 'hit' happens by it: you has one more turn."

/-! ## Checks of the data -/

private def sound : Content where
  skills := [{bolt with costs := [.meter .user "mana" 2]},{nope with does := [.deny .target]},
    {name := "burnt",learned := true,target := some (.foe .user .it &&& .here .it),does := [.give .target "burn" 2,.hit .target 1 "fire"]}]
  states := [burn]
  things := [player "p" "x",player "q" "y",mine "bolt" "deck",card "nope" 1 "hand",{person "m" "" 0 0 with stats := [("can:burnt",1),("take:fire",2)]}]
private def worldOf (c : Content) : World := World.ready {things := c.things.toArray}
#guard let c (s : String) : Content := {sound with things := {person "n" "" 0 0 with facts := [("save",s)]} :: sound.things}
  (c "bolt").faults == sound.faults && (c "blot").faults.length == sound.faults.length + 1
#guard sound.faults == [] && sound.unusable [worldOf sound] == [] && sound.loops == []
-- Wrong names of a skill, a card, a zone, a state and a kind of hit.
#guard let odd : Skill := {name := "bolt",does := [.use .user "blot",.give .target "brun"],card := some (.name .it "blot" &&& .mine "hnad")}
  let things := sound.things.map fun t => {t with stats := t.stats.map fun (k,x) => (if k == "take:fire" then "take:fier" else k,x)}
  let l := ({sound with things,skills := sound.skills ++ [odd]} : Content).faults.map fun (k,n,_) => (k,n)
  l.length == 6 && [("skill","bolt"),("skill","blot"),("name","blot"),("zone","hnad"),("meter","brun"),("hit","fier")].all l.contains
-- A cost above every purse, a card without a skill, and a target that never comes.
#guard let bad : Content := {sound with skills := [{bolt with costs := [.meter .user "mana" 12]},{name := "hunt",target := some (.kind .it "deer"),does := [.hit .target 1]}]}
  bad.unusable [worldOf sound] == [("skill","bolt"),("skill","hunt"),("card","bolt"),("card","nope")]
-- Two reactions that hit back at each other go on for ever. A kind of its own or a price ends it.
#guard let back (kind : String) (if_ : Test) (pay : List Act := []) : Content := {reactions := [{name := "thorns",on := "hit",role := .whom,does := .hit .target 1 kind :: pay,if_}]}
  (back "" .yes).loops == [["thorns"]] && (back "echo" (~~~.says "echo")).loops == [] && (back "echo" (.says "echo")).loops == [["thorns"]] &&
  (back "" (.holds .it "ready") [.fill .this "ready" (-1)]).loops == [] && (back "" (.holds .it "ready") [.fill .this "ready" (-1),.fill .this "ready" 1]).loops == [["thorns"]]
#guard let c : Content := {
      reactions := [{on := "moved",if_ := .says ">grave",does := [.draw .user]},{on := "drawn",does := [.queue .user "drop"]}],skills := [{name := "drop",does := [.move .target "grave"]}]}
  c.loops.length == 1 && (c.loops.headD []).length == 3

/-! ## Closed games and puzzles -/

/-- Take one to three stones. Who takes the last one wins. -/
private def stones : Closed (Nat × Nat) Nat where
  start _ _ := (10,0)
  asks s i := s.2 % 2 == i
  read := (·.toNat?)
  write := toString
  legal s _ m := 0 < m && m ≤ 3 && m ≤ s.1
  step s _ m := ((s.1 - m,s.2 + 1),[])
  over? s := if s.1 == 0 then some [(s.2 + 1) % 2] else none
  moves s _ := (List.range (min 3 s.1)).map (· + 1)
private def bet (coins : Nat) : World := {things := #[player "p" "x" [("coin",9)],player "q" "y" [("coin",coins)],tableOf "stones" [0,1] 7 (some ("coin",5))],tick := 1/10}
private def stoneMind (tries : Nat) : Mind (Positions (Nat × Nat)) where
  game := tables "stones" stones
  moves := stones.orders "stones" #[]
  worth w i := if w.events.any (fun e => e.kind == "won" && e.who == some i) || w.things.any (fun t => t.fact? "winners" == some (toString i)) then 1 else
      if w.things.any (fun t => t.fact? "state" == some "over") then -1 else 0
  over w := w.things.any fun t => t.fact? "state" == some "over"
  tries := tries
  depth := 12
private def stoneGame (first second : Nat) : World :=
  let w := bet 9
  let w := {w with things := w.things.mapIdx fun i t => if i < 2 then {t with facts := [("mind",toString i)]} else t}
  run (tables "stones" stones ++ minds "0" (stoneMind first) ++ minds "1" (stoneMind second)) w 60
#guard let w := run (tables "stones" stones ++ script [(0.5,{who := 0,verb := "stones",what := "2"}),(0.8,{who := 0,verb := "stones",what := "2"}),(1.1,
    {who := 1,verb := "stones",what := "3"})]) (bet 9) 15
  (has w "table").fact? "moves" == some "0:2;1:3" && (has w "table").count "coin" == 10
-- Who cannot pay the stake does not play, and nobody loses a coin.
#guard let (w,l) := record (tables "stones" stones) (bet 3) 15; heard l "cannot" "stones>stake" && (has w "p").count "coin" == 9
-- The search finds the winning play of the one who begins, and the winner takes the stake.
#guard let w := stoneGame 300 0; (has w "p").count "coin" == 14 && (has w "q").count "coin" == 4

private def puzzle : Tiles.Puzzle := {width := 6,height := 6,colors := 4,powers := [{name := "row",area := .row,births := [.line 4]}],goals := [(.tiles,40)],moves := 20}
#guard let b := Tiles.start puzzle 1 (.ofSeed 3); (Tiles.matches_ puzzle b).isEmpty && !(Tiles.moves puzzle b).isEmpty && b.tile.all (· != 0)
-- Each move clears at least three tiles and fills the board again.
#guard (List.range 5).all fun seed =>
  let b := Tiles.start puzzle 1 (.ofSeed seed)
  (Tiles.moves puzzle b).all fun m => let (c,l) := (Tiles.game puzzle).step b 0 m; 3 ≤ Tiles.count c .tiles && c.tile.all (· != 0) && (Tiles.matches_ puzzle c).isEmpty && l.any (·.1 == "cleared")
-- Full rows: two shapes fill the lowest row, and the rest falls by one.
private def rows : Tiles.Puzzle := {width := 4,height := 4,colors := 3,control := .lay [[(0,0),(1,0),(0,1),(1,1)]],find := .rows,refill := false}
#guard let b := Tiles.start rows 1 (.ofSeed 1)
  let one := ((Tiles.game rows).step b 0 (.put 0 0)).1
  let two := ((Tiles.game rows).step one 0 (.put 0 2)).1
  one.tile.countP (· != 0) == 4 && two.tile.all (· == 0) && Tiles.count two .tiles == 8
-- A line of four makes a power, and a pair of powers clears more than one power.
private def bare (p : Tiles.Puzzle) (l : List Nat) : Tiles.Board := {Tiles.start p 1 (.ofSeed 1) with tile := l.toArray}
private def small : Tiles.Puzzle where
  width := 4
  height := 4
  colors := 4
  refill := false
  slides := false
  powers := [{name := "row",area := .row,births := [.line 4]},{name := "storm",area := .color,gray := true}]
  pairs := [((1,1),.hit [.all])]
#guard let (b,_) := (Tiles.game small).step (bare small [1,2,1,1, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 1 5)
  Tiles.count b .tiles == 4 && b.tile.countP (Tiles.power · == 1) == 1
#guard let (b,_) := (Tiles.game small).step (bare small [17,18,3,4, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 0 1); b.tile.all (· == 0)
#guard let (b,_) := (Tiles.game small).step (bare small [32,2,3,4, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 0 1); !b.tile.any (Tiles.color · == 2)
#guard !(Tiles.game small).legal (bare small [1,2,3,4, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 0 1) && !(Tiles.game small).legal (bare small [1,2,3,4, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 0 5)
-- Draw a line, or drop a tile of the hand into a column that is not full.
#guard let p := {small with control := .draw 3 false}
  let b := bare p [1,2,3,4, 1,2,3,4, 1,1,2,3, 4,3,4,2]
  (Tiles.game p).legal b 0 (.draw [0,4,8,9]) && !(Tiles.game p).legal b 0 (.draw [0,4,9]) &&
  !(Tiles.game p).legal b 0 (.draw [0,4,0]) && Tiles.count ((Tiles.game p).step b 0 (.draw [0,4,8,9])).1 .tiles == 4
#guard let p := {small with control := .drop 1}
  let b := {bare p [1,0,0,0, 2,0,0,0, 3,0,0,0, 4,3,3,0] with hands := #[[3]]}
  !(Tiles.game p).legal b 0 (.put 0 0) && ((Tiles.game p).step b 0 (.put 0 3)).1.tile.countP (· != 0) == 4
-- A color with the weight 0 never comes.
#guard (Tiles.start {puzzle with weights := [1,0,3,2]} 1 (.ofSeed 5)).tile.all fun t => t != 2
-- Crates need hits beside them, and gifts leave at the bottom.
#guard let p : Tiles.Puzzle := {width := 3,height := 3,colors := 1,control := .tap 2,find := .none,refill := false,crates := [(6,1)],gifts := [2]}
  let b := Tiles.start p 1 (.ofSeed 1)
  let c := ((Tiles.game p).step b 0 (.tap 0)).1
  Tiles.count c .crate == 1 && Tiles.count c .gift == 1 && c.tile.all (· == 0)
-- A puzzle strikes an enemy of the world.
#guard let w : World := {things := #[floor,person "a" "x" 0 0,person "b" "y" 5 0,tableOf "tiles" [1] 3],tick := 1/10}
  let red : Reaction := {on := "cleared",does := [.hit (.best 1 (-Num.far .user .it) (.foe .user .it &&& .here .it)) .given]}
  let first := ((Tiles.game puzzle).moves (Tiles.start puzzle 1 (.ofSeed 3)) 0).headD default
  health (run (tables "tiles" (Tiles.game puzzle) ++ reactions [red] ++ script [(0.5,{who := 1,verb := "tiles",what := first.text})]) w 10) "b" ≤ 27

-- Tiles fall to the left, or to another side after each move.
#guard let p := {small with falls := [.left]}
  let b := ((Tiles.game p).step (bare p [1,1,1,2, 2,1,3,4, 3,4,2,3, 4,3,4,2]) 0 (.swap 0 1)).1
  (Tiles.fall p {bare p [0,0,3,0, 2,0,0,4, 3,4,2,3, 4,3,4,2] with turn := 0}).tile.toList.take 8 == [3,0,0,0,2,4,0,0] && b.tile.size == 16
#guard let p := {small with falls := [.down,.up]}
  (Tiles.fall p {bare p [0,0,0,0, 2,0,0,0, 0,0,0,0, 0,0,0,0] with turn := 0}).tile.getD 12 0 == 2 && (Tiles.fall p {bare p [0,0,0,0, 2,0,0,0, 0,0,0,0, 0,0,0,0] with turn := 1}).tile.getD 0 0 == 2
-- Crates grow after a move that leaves them alone.
#guard let p : Tiles.Puzzle := {width := 4,height := 2,colors := 2,control := .tap 2,find := .none,refill := false,slides := false,grows := 1}
  let b := {bare p [1,1,2,0, 1,1,2,2] with crate := #[0,0,0,1,0,0,0,0]}
  let far := ((Tiles.game p).step b 0 (.tap 0)).1
  let near := ((Tiles.game p).step b 0 (.tap 2)).1
  far.crate.toList.countP (· != 0) == 2 && near.crate.all (· == 0)
-- Two players share one board: they take turns, and the one with more points wins.
#guard let p := {puzzle with goals := [],moves := 2}
  let b := (List.range 4).foldl (fun (b : Tiles.Board) k => if (Tiles.game p).asks b (k%2) &&
      !(Tiles.game p).asks b (1 - k%2) then ((Tiles.game p).step b (k%2) (((Tiles.game p).moves b (k%2)).headD default)).1 else b) (Tiles.start p 2 (.ofSeed 2))
  b.turn == 4 && b.points.all (6 ≤ ·) && (Tiles.game p).over? b == some ((List.range 2).filter fun i => b.points.getD (1-i) 0 ≤ b.points.getD i 0)
-- Take a move back. Only the one who made it can do that, or nobody if the table does not allow it.
#guard let play (undo : Float) (who : Id) := (record (tables "stones" stones ++ script [(0.5,{who := 0,verb := "stones",what := "2"}),(0.8,{who,verb := "undo"}),(1.1,
      {who := 0,verb := "stones",what := "1"})])
    {bet 9 with things := (bet 9).things.modify 2 fun t => {t with stats := ("undo",undo) :: t.stats}} 15)
  let moves (undo : Float) (who : Id) := (has (play undo who).1 "table").fact? "moves"
  moves 1 0 == some "0:1" && moves 1 1 == some "0:2" && moves 2 1 == some "0:1" && moves 0 0 == some "0:2" && heard (play 1 1).2 "cannot" "stones>undo"

/-! ## Rooms -/

private def climb : Climb String := ⟨[#[⟨"fight",[0,1]⟩],#[⟨"rest",[0]⟩,⟨"shop",[0]⟩],#[⟨"fight",[]⟩]]⟩
private def journey (orders : List (Float × Order)) : World × Array (Float × Event) :=
  let guard_ : Reaction := {on := "entered",if_ := .kind .whom "fight",does := [.spawn {name := "foe",side := "y",kind := "foe"}]}
  let shut : Reaction := {on := "tick",role := .any,bearer := .kind .it "fight",does := [.if_ (.le 1 (.count (.kind .it "foe"))) [.mark .this "shut" 1 1] []]}
  let rest : Reaction := {on := "entered",if_ := .kind .whom "rest",does := [.fill .cause "health" 10]}
  let people : Array Thing := #[{player "p" "x" with meters := [("health",⟨5,20,0⟩)]},{name := "friend",ties := [(0,"follows",1)]}]
  record (rooms ++ reactions [guard_,shut,rest] ++ script orders) {things := people ++ roomsOf climb 2 (fun k => {name := k,kind := k}),tick := 1/10} 20
private def go (t : Float) (room : Id) : Float × Order := (t,{who := 0,verb := "enter",target := some room})
-- Nobody leaves a room with enemies, and only a way leads on. Followers come along.
#guard let (w,l) := journey [go 0.1 2,go 0.5 3]; roomOf w 0 == some 2 && roomOf w 1 == some 2 && heard l "cannot" "enter>way"
#guard let w := (journey [go 0.1 3]).1; roomOf w 0 == none
#guard let w := run (rooms ++ script [go 0.1 2,go 0.5 3,go 0.9 5]) {things := #[player "p" "x",floor] ++ roomsOf climb 2 (fun k => {name := k,kind := k}),tick := 1/10} 20; roomOf w 0 == some 5

/-- Fights cost health, coins buy strength in a shop, and a rest heals. The state is health, coins and strength. -/
private def trail : Route (Nat × Nat × Nat) where
  state w i := let t := (w.thing? i).getD default; ((t.level "health").toUInt64.toNat,t.count "coin",(t.base "force").toUInt64.toNat)
  visit w room s :=
    let (h,c,f) := s
    match (w.thing? room).map (·.kind) with
    | some "fight" => [(0.5,(h - (6-f),c+3,f)),(0.5,(h - (9-f),c+3,f))]
    | some "rest" => [(1,(min 20 (h+8),c,f))]
    | some "shop" => [(1,if 3 ≤ c then (h,c-3,f+3) else s)]
    | some "end" => [(1,(h - (16 - 2*f),c,f))]
    | _ => [(1,s)]
  over s := s.1 == 0
  worth s := if s.1 == 0 then 0 else 1 + s.1.toFloat/100
private def trailOf (floors : List (Array (Climb.Node String))) (health : Float) : World :=
  {things := #[{player "p" "x" [("coin",3)] with meters := [("health",⟨health,20,0⟩)],facts := [("guide","plan")]}] ++ roomsOf ⟨floors⟩ 1 (fun k => {name := k,kind := k}),tick := 1/10}
-- The plan sees that the strength from the shop is worth more than the rest before the last fight, and a weak traveller rests first.
#guard let m := [#[⟨"fight",[0,1]⟩],#[⟨"rest",[0]⟩,⟨"shop",[0]⟩],#[⟨"end",[]⟩]]
  let way (h : Float) := (record (rooms ++ guides "plan" trail) (trailOf m h) 30).2.toList.filterMap fun (_,e) => if e.kind == "entered" then e.whom else none
  way 20 == [1,3,4] && way 12 == [1,2,4] && (trail.ponder (trailOf m 20).ready 0).map (·.1) == #[1]

-- Rewards, a shop and a forge need no rule of their own: an offer of three cards from a stock, of which one goes to the deck, a card that leaves for coins, and a better card.
private def trades : List Skill :=
  [{name := "look",does := [.move (.some_ 3 (.zone .it "stock")) "offer"]},
   {name := "choose",target := some (.zone .it "offer"),does := [.copy .target .user "deck",.move (.all (.zone .it "offer")) "stock"],costs := [.goods .user "coin" (.stat .target "price")]},
   {name := "drop",target := some (.mine "deck"),does := [.remove .target],costs := [.goods .user "coin" 4]},
   {name := "forge",target := some (.mine "deck" &&& ~~~.has .it "better"),does := [.stat .target "force" (.base .target "force" + 3),.stat .target "better" 1]}]
#guard let stock := (List.range 5).map fun k => card s!"s{k}" 1 "stock" [("price",3)]
  let w : World := {tick := 1/10,things := #[player "p" "x" [("coin",8)],player "q" "",mine "old" "deck" [("force",1)],mine "bad" "deck"] ++ stock.toArray}
  let (v,_) := record (skills trades ++ script [order 0.1 0 "look"]) w 5
  let pick := ((List.range 5).find? fun k => zoneOf (v.things.getD (4+k) default) == "offer").getD 0
  let (u,l) := record (skills trades ++ script [order 0.1 0 "look",order 0.5 0 "choose" (some (4+pick)),order 0.9 0 "drop" (some 3),order 1.3 0 "forge" (some 2),order 1.6 0 "forge" (some 2),
      order 1.9 0 "drop" (some 2)]) w 25
  (pile v 1 "offer").size == 3 && (pile u 0 "deck").size == 2 && (has u "p").count "coin" == 1 && (has u "old").base "force" == 4 && (pile u 1 "stock").size == 5 &&
  heard l "cannot" "forge>target" && heard l "cannot" "drop>cost"

/-! ## Computer players -/

private def fightMind (tries : Nat) (loose : Float := 0.3) : Mind (((Unit × Array Sealed) × Unit) × Unit) where
  game := walk ++ turns ++ skills [cut,flame,heavy] ++ mortal
  moves w i := #[cut,heavy].flatMap (·.orders w i)
  score := Skill.worth [cut,flame,heavy]
  tries := tries
  depth := 6
  loose := loose
-- Cut the one who is nearly down first. The quick player sees it, and a player by chance loses more often.
private def low : World :=
  {things := #[floor,person "a" "x" 0 0,person "b" "y" 3 0,{person "c" "y" 0 3 with meters := [("health",⟨10,30,0⟩)]},scene "each" [1,2,3]],tick := 1/10}
private def asked : World := run (walk ++ turns) low 2
#guard (((fightMind 0 0).decide asked 1 ((fightMind 0).game.start asked) (.ofSeed 1)).1).any (·.target == some 3)
#guard (((fightMind 60).decide asked 1 ((fightMind 0).game.start asked) (.ofSeed 1)).1).any (·.target == some 3)
-- The choice cannot depend on hidden cards: another hand of the same size gives the same order. Here the whole veiled world is the same up to the places of the unknown cards.
#guard let w (a b : String) : World := table [mine "bolt" "hand",card a 1 "hand",card b 1 "deck"]
  let names (w : World) (seat : Id) (z : String) (seed : Nat) := (pile (veil w seat (.ofSeed seed)) 1 z).toList.map fun i => (w.things.getD i default).name
  let all := (List.range 20).map fun k => names (w "nope" "wolf") 0 "hand" k
  all.contains ["nope"] && all.contains ["wolf"] && (List.range 20).all fun k => names (w "nope" "wolf") 1 "hand" k == ["nope"]

-- In fog the player does not know an enemy behind a wall.
#guard let w : World := World.ready {things := #[floor,person "a" "x" 0 0,person "b" "y" 6 0,person "c" "y" 0 6,block "wall" ⟨3,0,2⟩ ⟨0.2,4,4⟩]}
  let v := veil w 1 (.ofSeed 1) true
  (v.find? "b").isNone && (v.find? "c").isSome && ((veil w 1 (.ofSeed 1)).find? "b").isSome

-- A closed game with a hidden card: the search of seat 1 imagines both cards, seat 0 knows its own one, and the real card stays.
private def guess : Closed (Nat × Nat) Nat where
  start _ d := ((d.roll 2).1,0)
  asks s i := s.2 == i
  read := (·.toNat?)
  write := toString
  legal _ _ m := m < 2
  step s _ _ := ((s.1,s.2 + 1),[])
  over? s := if s.2 == 2 then some [] else none
  moves _ _ := [0,1]
  hide s i d := if i == 1 then ((d.roll 2).1,s.2) else s
#guard let w := run (tables "guess" guess) {things := #[player "p" "x",player "q" "y",tableOf "guess" [0,1] 5],tick := 1/10} 3
  let hidden (w : World) : Option Nat := ((guess.at_ w #[] 2).map (·.1))
  let all (seat : Id) := (List.range 20).map fun k => hidden (veil w seat (.ofSeed k))
  (all 1).contains (some 0) && (all 1).contains (some 1) && (all 0).all (· == hidden w) && (hidden w).isSome
example {σ} (m : Mind σ) (w v : World) (i : Id) (s : σ) (d : Lab.Dice) (h : veil w i d m.fog = veil v i d m.fog) : m.decide w i s d = m.decide v i s d := m.decide_eq_of_veil_eq h

-- An enemy announces its next skill and follows its pattern.
#guard let guard_ : Skill := {name := "rest",does := [.fill .user "health" 1]}
  let w := three "each"
  let w := {w with things := (w.things.modify 1 fun t => {t with facts := [("pattern","two")]})}
  let rules := walk ++ turns ++ skills [cut,guard_] ++ patterns [cut,guard_] [("two",[{skill := "cut"},{skill := "rest"}])]
  let (v,l) := record rules w 40
  let passes := script ((List.range 40).flatMap fun k => [2,3].map fun i => (k.toFloat/10,{who := i,verb := "pass"}))
  let (u,e) := record (rules ++ passes) w 40
  (v.things.getD 1 default).fact? "intent" == some "rest" && kinds l "used" == [1] &&
  ((e.toList.filter fun (_,x) => x.kind == "used").map (·.2.what)).take 3 == ["cut","rest","cut"] && health u "b" + health u "c" ≤ 40

/-! ## Beside the other rules -/

/-- Three sides fight in turns on the deck of a ship that goes on. One of them swims in the sea, a fourth person steers and another one trades. -/
private def hull : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩},{shape := .box ⟨0.2,1,2⟩,frame := {at_ := ⟨-1,0,2⟩}}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1),("cell",1),("columns",10),("rows",4)]
private def punch : Attack := {verb := "punch",amount := 10,reach := 1,windup := 0}
private def sailors := #["a","b","c"]
private def all := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal ++ turns ++ boards ++ skills [cut,flame] ++ states [burn] ++ reactions [ready_] ++ rooms
private def voyage (rule : Rule σ) (n : Nat) : World × Array (Float × Event) :=
  let fighter (name side : String) (x y : Float) : Thing := person name side x y [("acts",2),("each:steps",3),("swim",2)] [("mind","m")] 2.7
  record rule
    {areas := #[sea]
     things := #[hull,fighter "a" "x" (-4.5) (-1.5),fighter "b" "y" 1.5 (-1.5),fighter "c" "z" (-2.5) 1.5,person "d" "" 4 0 [("swim",2)] [] 2.7,
         {person "e" "" 3 1.5 [] [] 2.7 with goods := [("rope",3)]},scene "each" [1,2,3] [("ends",1)]]} n
private def helm : Rule Unit := .of "helm" fun w => #[.order {who := 4,verb := "go",aim := ⟨1,0,0⟩}] ++ if w.steps == 20 then #[.order {who := 4,verb := "board",target := some 0},
    .order {who := 5,verb := "give",target := some 4,what := "rope",amount := 2}] else #[]
private def deck : Cells := let w := (voyage walk 0).1.ready; (Cells.look? w 0).getD default
private def crew : Mind Unit where
  game := .of "none" fun _ => #[]
  moves w i := #[({cut with reach := 2,costs := [.meter .user "acts" 1]} : Skill)].flatMap (·.orders w i) ++ deck.orders w i
  score w i o := if o.verb == "move" then deck.worth 1.5 w i o else 1
  tries := 0
  loose := 0
private def crewRules := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal ++ turns ++ boards ++ skills [{cut with reach := 2,costs := [.meter .user "acts" 1]},flame] ++ states [burn] ++
    reactions [ready_] ++ rooms
#guard (crewRules).doubles {} == [] && deck.board.size == 40
#guard let (w,l) := voyage (crewRules ++ helm ++ minds "m" crew) 700
  heard l "over" && heard l "stepped" && 15 < (has w "ship").at_.x && (has w "d").count "rope" == 2 && (sailors.toList.filter fun n => (w.find? n).isSome).length == 1 &&
  sailors.all fun n => (w.find? n).all fun _ => ((has w n).at_.x - (has w "ship").at_.x).abs < 5.5 && 2 < (has w n).at_.z
-- The list of the rules can have any order.
#guard (voyage (crewRules ++ helm ++ minds "m" crew) 150).1.things == (voyage (minds "m" crew ++ (helm ++ crewRules)) 150).1.things
