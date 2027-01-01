import Gamelib.World
import Gamelib.World.Show.Advice
import Gamelib.World.Show.Camera
import Gamelib.World.Show.Caption
import Gamelib.World.Show.Chart
import Gamelib.World.Show.Clock
import Gamelib.World.Show.Comfort
import Gamelib.World.Show.Cue
import Gamelib.World.Show.Doll
import Gamelib.World.Show.Figure
import Gamelib.World.Show.Hands
import Gamelib.World.Show.Input
import Gamelib.World.Show.Light
import Gamelib.World.Show.Music
import Gamelib.World.Show.Reach
import Gamelib.World.Show.Screen
import Gamelib.World.Show.Sound
import Gamelib.World.Show.Text
import Gamelib.World.Show.Tune
import Gamelib.World.Show.Watch
import Gamelib.World.Rules.MatterHands

/-! Input, pictures, sounds and screens look at one world from outside. The last part puts them beside the five first rules on a ship at sea. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Show
open Gamelib.World.Rules.Fight (Attack)
open Blockout (Vec)

private def person (name side : String) (at_ : Vec) (facts : List (String × String) := []) : Thing where
  name
  side
  facts
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := [("walk",5),("jump",5),("swim",2),("sight",20)]
  meters := [("health",⟨100,100,0⟩)]
private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨60,60,1⟩
private def me : List (String × String) := [("player","0")]
private def punch : Attack := {verb := "punch",amount := 10,reach := 1,windup := 0.3,knock := 1}
private def rules := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal
private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => (t/w.tick + 1e-6).floor.toUInt64.toNat == w.steps).toArray.map fun (_,o) => .order o
private def hold (who : Id) (o : Order) : Rule Unit := .of s!"hold {who} {o.verb}" fun _ => #[.order {o with who}]

private def rgb (r g b : Nat) : RGB := ⟨r.toUInt8,g.toUInt8,b.toUInt8⟩
private def has [BEq A] (l : List A) (x : List A) : Bool := x.all l.contains

/-! ## Input -/

private def contexts : List Show.Context := [{name := "rides",holds := fun _ _ t => t.on.isSome},{name := "page",holds := fun w i _ => (w.order? i "page").isSome,solo := true}]
private def pad : Scheme where
  name := "pad"
  devices := ["pad"]
  bindings := [
    {control := "left",verb := "go",on := .stick,aim := .stick,finger := "left thumb"},
    {control := "right",verb := "look",on := .turn 180,finger := "right thumb"},
    {control := "a",verb := "jump",early := 0.3,finger := "right thumb"},
    {control := "x",verb := "punch",aim := .look,finger := "right thumb"},
    {control := "x",verb := "wave",on := .command "left" [("down",0),("down forward",0),("forward",0)]},
    {control := "x",verb := "kick",with_ := ["lb"]},
    {control := "b",verb := "board",aim := .near 3 (want := some (.stat "seats"))},
    {control := "b",verb := "leave",context := "rides",on := .hold 0.5},
    {control := "y",verb := "sneak",on := .toggle},
    {control := "up",verb := "open",what := "bag",on := .tap},
    {control := "up",verb := "map",on := .hold 0.5},
    {control := "left.up",verb := "button",what := "up",context := "page"},
    {control := "left.down",verb := "button",what := "down",context := "page"},
    {control := "a",verb := "button",what := "ok",context := "page"},
    {control := "b",verb := "button",what := "back",context := "page"}]
private def mouse : Scheme where
  name := "mouse"
  devices := ["mouse"]
  fixed := some (90,-60)
  eye w i dir := let p := ((w.thing? i).map (·.at_)).getD {}; {at_ := p - dir.scale 20,aim := p}
  bindings := [
    {control := "left",verb := "pick",on := .drag},
    {control := "right",verb := "go",on := .reach,group := true},
    {control := "card",verb := "use",on := .drag},
    {control := "q",verb := "charge",on := .charge 1},
    {control := "w",verb := "go",on := .cross "w" "s" "a" "d",aim := .stick}]
private def headset : Scheme where
  name := "headset"
  devices := ["headset"]
  bindings := [
    {control := "right hand",verb := "limb",what := "right",on := .track,aim := .hand},
    {control := "right hand",verb := "punch",on := .swing 2 ⟨0,1,0⟩,aim := .look},
    {control := "right hand",verb := "draw",on := .zone ⟨0.2,-0.1,0.3⟩ 0.15},
    {control := "head",verb := "look",on := .face}]
private def e (device control : String) (time : Float) (down : Bool := true) (value : Vec := {}) (player : Nat := 0) : Show.Input := {time,player,device,control,down,value}
private def yard : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ me,floor,person "b" "x" ⟨4,0,1.1⟩,person "c" "x" ⟨5,1,1.1⟩,person "d" "y" ⟨-4,0,1.1⟩]}
private def typed (w : World) (schemes : List Scheme) (l : List Show.Input) (ticks : Nat := 60) (players : List Nat := [0]) : Array World :=
  reel (walk ++ input schemes (recorded l.toArray) contexts players) w ticks
private def orders (l : Array World) : List (Id × String) := (l.flatMap fun w => (w.orders.filter fun o => o.verb != "look" && o.verb != "holding").map fun o => (o.who,o.verb)).toList.eraseDups

-- Every binding gives its order. A binding that can never act and one without its context do not.
#guard [pad,mouse,headset].all fun s => (s.deaf yard contexts).isEmpty
#guard (({pad with bindings := pad.bindings ++ [{control := "x",verb := "never",with_ := ["z"],without := ["z"]},
    {control := "b",verb := "lost",context := "none"}]} : Scheme).deaf yard contexts).map (·.verb) == ["never","lost"]
#guard missing [pad,mouse] ["go","jump","accept"] ["accept"] == [("mouse","jump")] && pad.key? "kick" == some "lb + x" && pad.twice == []
#guard (pad.grasp.issues [["go","jump"],["look","punch"]]).map (·.1) == [["look","punch"]]
-- A press before the landing still counts, but only for the time of the buffer.
#guard let jumps (t : Float) := ((happened (typed yard [pad] [e "pad" "a" 0.5,e "pad" "a" 0.6 false,e "pad" "a" t,e "pad" "a" (t+0.05) false] 90)).filter (·.2.kind == "jump")).size
  jumps 1.4 == 2 && jumps 1.1 == 1
-- A held key before the button changes its meaning. A stick in the dead zone does nothing.
#guard orders (typed yard [pad] [e "pad" "lb" 0.2,e "pad" "x" 0.3,e "pad" "left" 0.3 true ⟨0.1,0,0⟩]) == [(0,"kick")]
-- A toggle stays on until the second press.
#guard ((typed yard [pad] [e "pad" "y" 0.1,e "pad" "y" 0.2 false,e "pad" "y" 0.5]).filter fun w => (w.order? 0 "sneak").isSome).size == 16
-- Two short presses give one order, and one press or two slow ones give none. A long press is a hold and not a tap. A charge gives its part at the release.
#guard let s : Scheme := {name := "pad",devices := ["pad"],bindings := [{control := "a",verb := "roll",on := .times 2},{control := "b",verb := "map",on := .hold 0.5},
    {control := "b",verb := "open",on := .tap},
    {control := "c",verb := "throw",on := .charge 1}]}
  let does (c : String) (l : List Float) := orders (typed yard [s] (l.zipIdx.map fun (t,i) => e "pad" c t (i % 2 == 0)) 70)
  does "a" [0.2,0.25,0.35,0.4] == [(0,"roll")] && does "a" [0.2,0.25] == [] && does "a" [0.2,0.25,1.2,1.25] == [] &&
  does "b" [0.2,0.3] == [(0,"open")] && does "b" [0.2,1] == [(0,"map")] &&
  (((typed yard [s] [e "pad" "c" 0.2,e "pad" "c" 0.7 false]).findSome? fun w => w.order? 0 "throw").any fun o => (o.amount - 0.5).abs < 0.06)
-- Two players with the same command. Each one does it toward the side to which the own body looks.
private def quarter (player : Nat) (x : Float) : List Show.Input :=
  [e "pad" "left" 0.2 true ⟨0,-1,0⟩ player,e "pad" "left" 0.25 true ⟨0.7*x,-0.7,0⟩ player,e "pad" "left" 0.3 true ⟨x,0,0⟩ player,e "pad" "x" 0.35 true {} player]
#guard let ring : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ me,floor,{person "b" "y" ⟨3,0,1.1⟩ [("player","1")] with frame := upright ⟨3,0,1.1⟩ 180}]}
  let does (x y : Float) := (orders (typed ring [{pad with fixed := some (90,0)}] (quarter 0 x ++ quarter 1 y) 60 [0,1])).filter (·.2 != "go")
  does 1 (-1) == [(0,"wave"),(2,"wave")] && does 1 1 == [(0,"wave"),(2,"punch")]
-- A box around two things of the own side, and a place to go to. The enemy does not come, and the commander stays. The first device input changes the scheme.
#guard let l := typed yard [pad,mouse] [e "mouse" "left" 0.2 true ⟨0.05,-0.3,0⟩,e "mouse" "left" 0.3 true ⟨0.9,0.5,0⟩,e "mouse" "left" 0.35 false ⟨0.9,0.5,0⟩,
    e "mouse" "pointer" 0.5 true ⟨0,-0.5,0⟩,e "mouse" "right" 0.5] 140
  let w := l.back?.getD {}
  let at_ (i : Id) : Vec := ((w.thing? i).map (·.at_)).getD {}
  orders l == [(0,"pick"),(2,"go"),(3,"go")] && (at_ 2).y < -3 && (at_ 3).y < -3 && (at_ 0).length < 1.2 && (at_ 4).x == -4
-- A tracked hand gives its place in each tick, and a fast movement ahead gives a blow. A slow one does not.
#guard let move (v : Float) := (orders (typed yard [headset] ((List.range 20).map fun i => e "headset" "right hand" (i.toFloat*0.025) true ⟨0.6,0.3 + v*0.025*max 0 (i.toFloat-5),0⟩))).map (·.2)
  move 3 == ["limb","punch"] && move 1 == ["limb"]

-- The look in numbers: a stick turns by 180 degrees in a second, a mouse by two degrees for a unit, and a tracked head gives the direction itself.
private def looked (b : Binding) (l : List Show.Input) : Vec :=
  (((typed yard [{name := "pad",devices := ["pad"],bindings := [b]}] l 60).back?.bind (·.order? 0 "look")).map (·.aim)).getD {}
private def about (a b : Vec) (most : Float := 0.01) : Bool := (a - b).length < most
#guard about (looked {control := "right",verb := "look",on := .turn 180} [e "pad" "right" 0.2 true ⟨1,0,0⟩,e "pad" "right" 0.7 true ⟨0,0,0⟩]) ⟨0,-1,0⟩
#guard about (looked {control := "right",verb := "look",on := .turn 180} [e "pad" "right" 0.2 true ⟨0,0.5,0⟩,e "pad" "right" 0.7 true ⟨0,0,0⟩]) ⟨0.7071,0,0.7071⟩
#guard about (looked {control := "move",verb := "look",on := .mouse 2} [e "pad" "move" 0.2 true ⟨45,0,0⟩]) ⟨0,-1,0⟩ &&
    about (looked {control := "right",verb := "look",on := .turn 180} [e "pad" "right" 0.2 true ⟨0.1,0,0⟩]) ⟨1,0,0⟩
#guard about (looked {control := "head",verb := "look",on := .face} [e "pad" "head" 0.2 true ⟨0,1,1⟩]) ⟨0,0.7071,0.7071⟩
-- Two keys ahead and to the right make one direction of full length. Opposite keys make none.
private def four : Scheme := {name := "pad",devices := ["pad"],bindings := [{control := "w",verb := "go",on := .cross "w" "s" "a" "d",aim := .stick}]}
#guard let l := typed yard [four] [e "pad" "w" 0.2,e "pad" "d" 0.2]; (l.back?.bind (·.order? 0 "go")).any fun o => about o.aim ⟨0.7071,-0.7071,0⟩
#guard orders (typed yard [four] [e "pad" "w" 0.2,e "pad" "s" 0.2]) == []
-- A zone acts at its edge and not before. It acts again only after the hand is clearly out.
private def drawn (l : List Float) : Nat :=
  let s : Scheme := {name := "headset",devices := ["headset"],bindings := [{control := "hand",verb := "draw",on := .zone ⟨0.2,0,0.3⟩ 0.15}]}
  ((typed yard [s] (l.zipIdx.map fun (x,i) => e "headset" "hand" (0.1 + i.real*0.1) true ⟨0.2 + x,0,0.3⟩) 90).filter fun w => (w.order? 0 "draw").isSome).size
#guard drawn [0.5,0.16] == 0 && drawn [0.5,0.14] == 1 && drawn [0.5,0.14,0.17,0.14] == 1 && drawn [0.5,0.14,0.19,0.14] == 2
-- A hand lets go in its movement. The throw of another rule gets the direction and the part of the full speed. A hand at rest only drops.
private def lob (v : Float) (up : Float := 0) : Array World :=
  let s : Scheme := {name := "headset",devices := ["headset"],bindings := [{control := "trigger",verb := "throw",on := .fling "hand" 6,aim := .hand}]}
  let yard : World := {things := #[{person "a" "x" ⟨0,0,1.1⟩ me with stats := [("lift",20),("toss",10)]},floor,
      {name := "stone",mass := 1,parts := #[{shape := .ball 0.1}],frame := {at_ := ⟨0.6,0,0.2⟩}}]}
  reel (Matter.carry ++ input [s] (recorded (#[e "headset" "trigger" 0.3] ++ ((Array.range 20).map fun i => e "headset" "hand" (0.5 + i.real*0.025) true ⟨0.1,v*0.025*i.real,0.2 + up*0.025*i.real⟩) ++
      #[e "headset" "trigger" 0.9 false])) ++
    script [(0.2,{who := 0,verb := "take",target := some 2})]) yard 50
#guard let o (v up : Float) := ((lob v up).findSome? (·.order? 0 "throw")).getD default
  (o 3 0).amount > 0.49 && (o 3 0).amount < 0.51 && about (o 3 0).aim.unit ⟨1,0,0⟩ && about (o 3 3).aim.unit ⟨0.7071,0,0.7071⟩ && (o 12 0).amount == 1 && (o 0 0).amount == 0
#guard let fast (v : Float) : Float := ((lob v)[40]?.bind (·.thing? 2)).elim 0 (·.velocity.x); 4 < fast 3 && 8 < fast 12 && fast 0 < 0.5 && (happened (lob 3)).any (·.2.kind == "thrown")
-- The part of a hold for a ring on the screen.
#guard let s : Scheme := {name := "pad",devices := ["pad"],bindings := [{control := "b",verb := "map",on := .hold 0.5}]}
  let l := typed yard [s] [e "pad" "b" 0.2]
  let part (k : Nat) : Option Float := (l[k]?.bind (·.order? 0 "holding")).map (·.amount)
  (part 19).any (fun x => (x - 0.5).abs < 0.06) && part 8 == none && part 40 == none
-- A device that comes late, loses a hand, and cannot see it behind the head.
#guard let d : Device := {lag := 0.05,rate := 100,tracked := ["hand"],drops := 0}
  let l := d.sees #[e "headset" "head" 0 true ⟨0,0,0.6⟩,e "headset" "hand" 0.101 true ⟨0,0.3,0⟩,e "headset" "hand" 0.2 true ⟨0,-0.2,0⟩,e "headset" "hand" 0.3 true ⟨0,-0.2,0⟩,
      e "headset" "hand" 0.4 true ⟨0,0.3,0⟩]
  l.map (fun e => ((100*e.time).round,e.down)) == #[(5,true),(16,true),(25,false),(45,true)]
#guard let stream := (Array.range 4000).map fun i => e "headset" "hand" (i.real*0.025) true ⟨0,0.3,0⟩
  let losses (n : Nat) := (({tracked := ["hand"],drops := n} : Device).sees stream 3).foldl (fun m e => if e.down then m else m+1) 0
  losses 0 == 0 && 5 < losses 100 && losses 100 < 25

/-! ## Cues and animations -/

private def red : SpellEffect.Layer := {name := "arc",area := .fan 1.7 90,color := rgb 255 60 60,start := 0,full := 0.02,fade := 0.4,stop := 0.6}
private def table : List Row := [
  {on := .event "swing",channel := "sound",asset := "whoosh",priority := 2,layers := [red]},
  {on := .event "hit",channel := "sound",asset := "thud",spot := .whom,full := 20},
  {on := .while_ (.speed 1),channel := "sound",asset := "steps"},
  {on := .passes "health" 0.85,channel := "screen",asset := "red"},
  {on := .event "gone",channel := "sound",asset := "end",delay := 0.1}]
private def fight := reel (rules ++ script [(0.5,{who := 0,verb := "punch"}),(1.5,{who := 0,verb := "punch"}),(2,{who := 1,verb := "jump"})])
  {things := #[person "a" "x" ⟨0,0,1.1⟩ me,person "b" "y" ⟨1.5,0,1.1⟩,floor]} 120
private def shown := (cues table [("sound",2)]).over fight
-- There is one set of cues for each tick, so every check can read the two side by side.
example : shown.size = fight.size := View.over_size ..
private def begins (l : Array Cues) : List String := (l.flatMap fun c => c.begins.map (·.asset)).toList
#guard (begins shown).take 5 == ["whoosh","thud","whoosh","thud","red"] && (begins shown).contains "steps"
#guard (uncued table fight).map (·.1) |>.contains "jump"
#guard !(((uncued table fight).map (·.1)).contains "swing")
-- At the limit of a channel, the important sound pushes the other one away.
#guard let l := (cues ((List.replicate 2 {on := .event "swing",channel := "sound",asset := "low"}) ++ table.take 1) [("sound",2)]).over fight
  (begins l).take 3 == ["low","low","whoosh"] && (dropped l).isEmpty && !(dropped ((cues (table.take 1 ++ table.take 1) [("sound",1)]).over fight)).isEmpty
-- The warning comes 0.275 seconds before the hit.
#guard unwarned fight shown 0.25 == [] && (unwarned fight shown 0.4).length == 2 && (unwarned fight ((cues []).over fight) 0.1).length == 2
-- A rock falls on a place and a shot flies. The warning stays with each one and ends with it. Harm without a cue, and a cue that is too late, are found also if nobody was hit.
private def rock (land : Nat) (hits : Bool := true) (source : Option Id := none) : Array World :=
  reel (.of "rock" fun w => if w.steps < 2 || land < w.steps then #[] else
    if w.steps == land then (if hits then #[.hit {target := 0,amount := 10,kind := "fall",source}] else #[]) else
    #[.threat {at_ := ⟨1,0,0⟩,radius := 2,due := (land - w.steps).toFloat*w.tick,kind := "fall",source},
      .threat {at_ := ⟨-9 + 4*w.time,5,1⟩,velocity := ⟨4,0,0⟩,radius := 0.2,kind := "shot",source := some 1}])
    {things := #[person "a" "x" ⟨0,0,1.1⟩ me,person "b" "y" ⟨-9,5,1.1⟩,floor]} 60
private def falls : List Row := [{on := .threat "fall",channel := "effect",asset := "ring"},{on := .threat "shot",channel := "effect",asset := "glow"}]
#guard let l := rock 30
  let c := (cues falls).over l
  let of_ (k : Nat) := ((c.getD k {}).plays).map fun c => (c.asset,(c.at_.x*10).round/10,c.size,c.stop.isNone)
  (c.flatMap (·.begins)).map (·.asset) == #["ring","glow"] && (c.flatMap (·.ends)).map (·.asset) == #["ring","glow"] && (of_ 5).size == 2 && (of_ 5)[0]? == (of_ 20)[0]? && of_ 40 == #[] &&
  ((c.getD 20 {}).plays.getD 1 default).at_ == ((l.getD 20 {}).threats.getD 1 default).at_ &&
  untold l c == [] && (untold l c 1).length == 2 && (untold l (c.map fun _ => {})).map (·.had) == [none,none] && ((untold l ((cues (falls.take 1)).over l)).map (·.kind)) == ["shot"]
#guard let late := falls.map ({· with delay := 0.5}); (untold (rock 30 false) ((cues late).over (rock 30 false))).length == 2 && untold (rock 200) ((cues []).over (rock 200)) == []
#guard unwarned (rock 30) ((cues falls).over (rock 30)) 0.5 == [] && (unwarned (rock 30) ((cues (falls.drop 1)).over (rock 30)) 0.5).length == 1 &&
    (unwarned (rock 8) ((cues falls).over (rock 8)) 0.5).length == 1
-- A beam is a row of threats. One joined cue tells all of them, and a cue for a part of them does not exist without the join.
#guard let l := reel (.of "beam" fun w => if w.steps < 2 || 20 < w.steps then #[]
    else (Array.range 5).map fun i => .threat {at_ := ⟨i.real*2,0,0⟩,radius := 1,due := 0.5,kind := "beam",source := some 0}) {things := #[floor]} 40
  let c (join : Join) := (cues [{on := .threat "beam",channel := "effect",asset := "line",join}]).over l
  ((c .all).flatMap (·.begins)).map (·.count) == #[5] && untold l (c .all) == [] && ((c .apart).flatMap (·.begins)).size == 5 && untold l (c .apart) == [] &&
      (untold l ((cues []).over l)).length == 5
-- Ten pellets make ten cues or one. The order of equal cues is the order of the events, and each cue has its own number.
private def pellets : Array World := reel (.of "gun" fun w => if w.steps == 3 then (Array.range 4).map fun i => .hit {target := i%2,amount := 30,source := some 2,kind := "pellet"} else #[])
  {things := #[person "a" "x" {},{person "b" "y" ⟨3,0,0⟩ with meters := [("armor",⟨40,40,0⟩),("health",⟨10,100,0⟩)]},person "c" "z" ⟨9,0,0⟩],soak := ["armor","health"]} 8
#guard let made (j : Join) := ((cues [{on := .event "hit",channel := "sound",asset := "thud",spot := .whom,full := 120,join := j,gap := if j == .apart then 0 else 1},
    {on := .event "hit",channel := "effect",asset := "x"}]).over pellets).flatMap (·.begins)
  let thuds (j : Join) := ((made j).filter (·.asset == "thud")).map fun c => (c.whom,c.count,(120*c.strength).round)
  thuds .apart == #[(some 0,1,30),(some 1,1,30),(some 0,1,30),(some 1,1,20)] && (thuds .pair).map (fun c => (c.1,c.2.1)) == #[(some 0,2)] && (thuds .all).map (·.2.1) == #[4] &&
  (made .apart).map (·.serial) == Array.range 8
-- After each pellet the bars have their own state. The armor goes first, and nothing falls below empty.
#guard let k := (pellets.findIdx? (!·.hits.isEmpty)).getD 0
  (tallies (pellets.getD (k-1) {}) (pellets.getD k {})).map (fun (h,l) => (h.target,l)) == #[(0,[("health",70)]),(1,[("armor",10),("health",10)]),(0,[("health",40)]),(1,[("armor",0),("health",0)])]
#guard misplaced falls [("effect","ring"),("sound","glow")] == [("effect","glow",["sound"])] && misplaced falls [("effect","ring"),("effect","glow")] == [] &&
    misplaced (falls.take 1) [] == [("effect","ring",[])]
-- An event without a body and without a place still has its cue, and everybody hears it. A star takes all texts with one start.
#guard let news : Rule Unit := .of "news" fun w => if w.steps == 3 then #[.event {kind := "wave",what := "phase=2"}] else #[]
  let w := reel news {things := #[person "a" "x" ⟨50,0,1.1⟩,floor]} 6
  let heard (what : String) := ((cues [{on := .event "wave" what,channel := "sound",asset := "horn"}]).over w).flatMap (·.begins)
  (heard "phase=*").any (·.everywhere) && (heard "stage=*").isEmpty && (mix (w.back?.getD {}) {} {at_ := ⟨50,0,1⟩,aim := ⟨51,0,1⟩} (some 0) (fun _ => 60) (heard "*")).map (·.heard.level) == [60]
-- The color of a warning against the ground.
#guard let d : SpellEffect.Demands := {grounds := [rgb 60 60 60]}
  tints table d == [] && (tints table {d with grounds := [rgb 200 60 60]}).any (fun (n,i) => n == "whoosh" && i matches .faint ..) &&
  (tints [{on := .event "swing",channel := "effect",asset := "x",layers := [red,{red with name := "b",color := rgb 60 255 255}]}] d).any (·.2 matches .clash ..)
#guard rapid shown "sound" == 3 && rapid shown "screen" == 1
-- The rules themselves tell where a blow hits. A picture that is too small, too large or too late does not fit.
private def prints := footprint rules {things := #[person "a" "x" ⟨0,0,1.1⟩,floor]} 0 "punch" (person "d" "y" {}) 3 0.5 1
#guard pictured [red] prints == [] && pictured [] prints == [.noFocus]
#guard (pictured [{red with area := .fan 1 90}] prints).any (· matches .hidden ..) && (pictured [{red with area := .fan 3 90}] prints).any (· matches .overstates ..) &&
  (pictured [{red with start := 0.28,full := 0.29}] prints).any (· matches .hidden ..)
#guard let l := casts table fight shown; l.length == 2 && l.all fun c => c.skill.strikes.length == 1

private def clips : List Clip := [
  {name := "punch",on := .did "swing",long := 0.55,loops := false,contact := some 0.3},
  {name := "hurt",on := .got "hit",long := 0.3,loops := false},
  {name := "fall",on := .no .stands},
  {name := "run",on := .speed 0.5,stride := 4},
  {name := "stand",on := .stands}]
private def names (l : List Clip) (i : Id) (reel : Array World) : List String := ((figures l).over reel).toList.foldl (init := []) fun out p => match (p.getD i none).map (·.clip) with
  | some n => if out.getLast? == some n then out else out ++ [n]
  | none => out
#guard names clips 0 fight == ["fall","stand","punch","stand","punch","stand"] && (names clips 1 fight).take 4 == ["fall","stand","hurt","stand"]
private def figs (l : List Clip) := (figures l).over fight
#guard bare fight (figs clips) == [] && (bare fight (figs (clips.take 2))).length == 2 && misses clips fight (figs clips) == []
#guard let late := clips.map fun c => if c.contact.isSome then {c with contact := some 0.1} else c; (misses late fight (figs late)).length == 2
-- The feet stand still on the ground if the stride fits the speed.
#guard let run := reel (walk ++ hold 0 {who := 0,verb := "go",aim := ⟨1,0,0⟩}) {things := #[person "a" "" ⟨-9,0,1.1⟩,floor]} 60
  let slip (stride : Float) := let c := clips.map fun c => {c with stride := if c.stride == 0 then 0 else stride}; slides c run ((figures c).over run)
  slip 4 == [] && (slip 1).length == 1

-- The parts of all clips make one, also if a fade begins in a fade, and no part jumps.
private def parts (p : Pose) (n : String) : Float := (p.weights.filter (·.1 == n)).foldl (fun (m : Float) x => m + x.2.2) 0
#guard let slow := clips.map ({· with fade := 0.3})
  let l := ((figures slow).over (reel (rules ++ script [(0.5,{who := 0,verb := "jump"}),(0.65,{who := 0,verb := "punch"})]) {things := #[person "a" "x" ⟨0,0,1.1⟩ me,
      floor]} 100)).filterMap (·.getD 0 none)
  l.all (fun p => ((p.weights.foldl (fun (m : Float) x => m + x.2.2) 0) - 1).abs < 1e-6) && l.any (3 ≤ ·.weights.length) &&
  (List.range (l.size - 1)).all fun k => ["punch","stand","fall"].all fun n => (parts (l.getD k default) n - parts (l.getD (k+1) default) n).abs < 0.1
-- Between a walk and a run, both clips mix by the speed and the feet stand.
#guard let gait : List Clip := [{name := "walk",on := .speed 0.5,stride := 2,faster := some ("run",6),fade := 0},{name := "stand",on := .stat "walk"}]
  let l := reel (walk ++ hold 0 {who := 0,verb := "go",aim := ⟨1,0,0⟩}) {things := #[person "a" "" ⟨-9,0,1.1⟩,floor]} 60
  let shown := (figures gait).over l
  let p := ((shown.back?.getD #[]).getD 0 none).getD default
  (parts p "run" - 0.75).abs < 0.01 && (parts p "walk" - 0.25).abs < 0.01 && p.rate == 1 && slides gait l shown == []
-- The same pose turns the bones of a puppet, and the values of the body move a face.
private def bone (angle : Float) : Puppet.Motion := {clip := {name := "x",rate := 30,length := 30,tracks := [(⟨"arm",.turn⟩,.of [(0,angle),(30,angle)])]}}
#guard let p : Pose := {row := 0,clip := "b",mix := 0.25,old := [("a",0,1)]}
  ((p.frame [("a",bone 0),("b",bone 40)]).joints.map (·.2)) == [10] && (p.frame []).joints == []
private def hair : Puppet.Hang := {name := "hair",gravity := 980,pulls := [{channel := "way",shift := 10}],links := [{out := "hair",length := 20,drag := 2}]}
private def looks : List Puppet.Param := [{name := "eye",low := 0,high := 1,rest := 1},{name := "lean",low := -5,high := 5,rest := 0},{name := "hair",low := -60,high := 60,rest := 0}]
#guard let m : Puppet.Model := {params := looks,deformers := [],layers := [],hangs := [hair]}
  let links : List Channel := [{param := "eye",source := .meter "health"},{param := "lean",source := .speed},{param := "way",source := .place 0}]
  let l := reel (rules ++ script ((0.1,{who := 0,verb := "punch"}) :: (List.range 5).map fun k => (1 + k.real/40,{who := 1,verb := "go",aim := ⟨1,0,0⟩}))) {things := #[person "a" "x" ⟨0,0,1.1⟩ me,
      person "b" "y" ⟨1.5,0,1.1⟩,floor]} 60
  let v := (doll m links clips 1).over l
  let get (k : Nat) (n : String) : Float := (((v.getD k []).find? (·.1 == n)).map (·.2)).getD 9
  get 10 "eye" == 1 && get 59 "eye" < 1 && ((List.range 60).any fun k => 0.5 < get k "lean") && get 0 "hair" == 0 && (List.range 60).any fun k => 1 < (get k "hair").abs

/-! ## Cameras, sound and light -/

private def wall := block "wall" ⟨0,-4,1.5⟩ ⟨6,0.3,3⟩
private def room : World := ({things := #[person "a" "x" ⟨0,0,1.1⟩ me,person "b" "y" ⟨3,0,1.1⟩,floor,wall]} : World).ready
private def still := reel (rules ++ hold 0 {who := 0,verb := "look",aim := ⟨0,1,0⟩}) room 40
private def film (r : Show.Rig) := (camera {rig := r} (playerAnd 0 20)).over still
private def eye (r : Show.Rig) : Vec := (((film r).back?.bind (·.view)).map (·.at_)).getD {}
-- The wall stops the camera behind the body. Without this the picture shows only the wall.
#guard (eye (.behind)).y > -3.9 && (eye (.behind)).y < -3.5 && pictures still (film (.behind)) (playerAnd 0) == []
#guard let blind := (film (.behind)).map fun s => {s with view := s.view.map fun v => {v with at_ := ⟨0,-5,1.1⟩}}
  (pictures still blind (playerAnd 0)).any (· matches .lost ..)
-- Two fighters fit into the picture. A camera over the shoulder shows who speaks.
#guard pictures still (film (.group)) (playerAnd 0 20) == [] && pictures still (film (.talk)) (playerAnd 0 20) == [] && (eye (.spots [⟨0,-8,2⟩,⟨8,8,3⟩])).x == 8
#guard let v (p : Vec) : Shot := {view := some {at_ := p,aim := ⟨1.5,0,1⟩}}
  pictures #[room,room] #[v ⟨1.5,5,1⟩,v ⟨1.5,-3,1⟩] (playerAnd 0 20) == [.swapped 0]

-- Three people talk. Each shot shows the one who speaks, and two at the same time come into one picture. No cut goes over the line.
private def three := reel (walk ++ Rule.of "talk" fun w => ([(0.2,0,some 1),(1.5,2,some 0),(3,1,none),(4.5,0,none),(4.7,2,none)].filterMap fun (t,i,j) =>
  if w.time ≤ t && t < w.time + w.tick then some (.event {kind := "said",who := some i,whom := j}) else none).toArray)
  {things := #[person "a" "" ⟨0,0,1.1⟩,person "b" "" ⟨2,0,1.1⟩,person "c" "" ⟨1,2,1.1⟩,floor]} 260
private def shots := (camera {rig := .talk} fun _ => [0,1,2]).over three
#guard let at_ (t : Nat) := (shots.getD t {})
  ((at_ 40).speaker,(at_ 40).listener) == (some 0,some 1) && ((at_ 80).speaker,(at_ 80).listener) == (some 2,some 0) && ((at_ 150).speaker,(at_ 150).listener) == (some 1,some 2) &&
  (at_ 200).wide && !(at_ 150).wide && (three.zip shots).all (fun (w,s) => s.view.all fun v => s.speaker.all fun i => shows w v i) &&
  [0,2].all (fun i => (at_ 200).view.any fun v => shows (three.getD 200 {}) v i) && !(pictures three shots fun _ => [0,1,2]).any (· matches .swapped _)

private def ear (p : Vec) : Viewpoint := {at_ := p,aim := p + ⟨0,1,0⟩}
private def crew (i : Id) : Bool := i < 2
-- A sound at the right comes from the right. Behind the wall it is quieter and dull, and it comes around the edge. Without the wall it is clear. A sound that comes near sounds higher.
#guard let free := {room with things := room.things.pop}
  match hear room {} (ear ⟨0,0,1⟩) ⟨5,0,1⟩ 70 crew,hear room {} (ear ⟨0,0,1⟩) ⟨0,-8,1⟩ 70 crew,hear free {} (ear ⟨0,0,1⟩) ⟨0,-8,1⟩ 70 crew ⟨0,30,0⟩ with
  | some a,some b,some c => 0.99 < a.side && b.around && b.behind && b.level + 5 < c.level && 1.05 < c.pitch && !c.around && c.dull < b.dull
  | _,_,_ => false
#guard (hear room {} (ear ⟨0,0,1⟩) ⟨0,8,1⟩ 20 crew).isNone && ((hear room {} (ear ⟨0,10,1⟩) ⟨0,8,1⟩ 70 crew {} {} 1).any (·.echoes.length == 1))
-- A closed room rings, and a field does not. Water keeps the sounds of the air out.
private def hall : World := ({things := #[block "a" ⟨0,0,-5.1⟩ ⟨10,10,0.2⟩,block "b" ⟨0,0,5.1⟩ ⟨10,10,0.2⟩,
  block "c" ⟨-5.1,0,0⟩ ⟨0.2,10,10⟩,block "d" ⟨5.1,0,0⟩ ⟨0.2,10,10⟩,
    block "e" ⟨0,5.1,0⟩ ⟨10,0.2,10⟩,
  block "f" ⟨0,-5.1,0⟩ ⟨10,0.2,10⟩]} : World).ready
#guard 2 < ring hall {} {} && ring room {} ⟨0,0,1⟩ == 0
-- A yard with two walls that stand across from each other gives one echo from each wall and then the double ones, each later and quieter.
private def canyon : World := ({things := #[block "a" ⟨-10,0,0⟩ ⟨0.2,40,40⟩,block "b" ⟨14,0,0⟩ ⟨0.2,40,40⟩]} : World).ready
#guard let get (n : Nat) (o : Acoustic := {}) := ((hear canyon o (ear ⟨0,0,0⟩) ⟨1,0,0⟩ 90 (fun _ => false) {} {} n).map (·.echoes)).getD []
  let ways := (get 9).map fun (t,_) => (t*343 + 1).round.toUInt64.toNat
  ways == [21,27,47,49] && ((get 9).zip ((get 9).drop 1)).all (fun (a,b) => a.1 < b.1 && b.2 < a.2) && (get 1).length == 1 && (get 9 {bounces := 1}).length == 2 && get 0 == []
private def pool : World := {areas := #[{name := "pool",kind := "water",at_ := ⟨0,0,-2⟩,size := ⟨9,9,4⟩,density := 1000}]}
#guard match hear pool {} (ear ⟨0,0,-1⟩) ⟨3,0,-1⟩ 70,hear pool {} (ear ⟨0,0,-1⟩) ⟨3,0,1⟩ 70 with
  | some a,some b => b.level + 20 < a.level && a.delay < 0.003 && a.dull < b.dull
  | _,_ => false

private def night : Sun := {strength := 0,sky := 0}
private def lamp : Thing := {name := "lamp",frame := {at_ := ⟨0,-6,1⟩},stats := [("glow",10)]}
#guard let w := ({room with things := room.things.push lamp} : World).ready
  0.5 < lit w night ⟨0,-9,1⟩ && lit w night ⟨0,0,1⟩ == 0 && lit w night ⟨0,-17,1⟩ == 0 &&
  (dark #[w] (fun _ => night) (.stat "walk")).length == 2 && dark #[w] (fun _ => .at_ 12) (.stat "walk") == []
#guard 0.9 < lit room {} ⟨10,10,0⟩ (some Vec.up) && lit room {heading := -90,height := 30} ⟨0,-3,0⟩ (some Vec.up) == 0.2
-- Smoke stays below a roof and keeps its amount. In the open it rises away.
private def smokes (roof : Bool) : Smoke × Air :=
  let air : Air := {low := ⟨-8,-8,0⟩,n := (16,16,8)}
  let fire : Thing := {name := "fire",frame := {at_ := ⟨0,0,0.5⟩},stats := [("smoke",10)]}
  ((air.smoke.over (reel (.of "none" fun _ => #[]) {things := #[floor,fire] ++ if roof then #[block "roof" ⟨0,0,4.5⟩ ⟨8,8,1⟩] else #[]} 200)).back?.getD default,air)
#guard let (s,a) := smokes true
  let (o,_) := smokes false
  (s.total + s.out - 50.25).abs < 0.01 && 10*s.at_ a ⟨0.5,0.5,5.5⟩ < s.at_ a ⟨0.5,0.5,3.5⟩ && s.at_ a ⟨0.5,0.5,4.5⟩ == 0 && o.total < s.total && s.passes a ⟨-5,0,3⟩ ⟨5,0,3⟩ < 0.5
#guard let bits (w : World) : Array Spark := if w.steps == 1 then
    #[{at_ := ⟨0,0,2⟩,velocity := ⟨1,0,0⟩,life := 4,bounce := 0.5},{at_ := ⟨0,0,2⟩,velocity := ⟨1,0,0⟩,life := 4}] else #[]
  let s := (sparks bits).over (reel (.of "none" fun _ => #[]) {things := #[floor]} 190)
  s[20]?.map (·.size) == some 2 && s[60]?.map (·.size) == some 1 && s[60]?.any (·.all (0 ≤ ·.at_.z)) && s[180]?.map (·.size) == some 0

-- A blow near the ear is heard, and one that is too quiet at the ear is a fault.
#guard let ears (w : World) : Option (Viewpoint × Id) := (w.thing? 0).map fun t => (ear t.at_,0)
  unheard fight shown {} ears (fun _ => 70) == [] && !(unheard fight shown {} ears (fun _ => 1)).isEmpty

-- The camera of a fast drive with turns makes people sick. The same way with the real body does not.
private def drive (turn speed t : Float) : Viewpoint := let p : Vec := ⟨speed*t,0,1.7⟩; {at_ := p,aim := p + Vec.heading (turn*t)}
private def views (f : Float → Viewpoint) : Array (Float × Viewpoint) := (Array.range 4800).map fun i => let t := i.toFloat/40; (t,f t)
#guard let c : BodyPlay.Comfort := {}
  let felt := Show.scenes (views (drive 90 5)) (head := fun t => {at_ := ⟨5*t,0,0⟩,heading := 90*t})
  1000 < c.peak {name := "a"} (Show.scenes (views (drive 90 5))) && c.peak {name := "a"} felt == 0 && felt.all (·.rest)
-- A turn by jumps counts as jumps and not as a speed.
#guard (Show.scenes (views fun t => drive 30 0 (t/2).floor)).all fun s => s.turn == 0 && 23 ≤ s.snaps
#guard (signs {things := #[block "sign" ⟨0.3,0,1.7⟩ ⟨0.1,0.1,0.1⟩]} {at_ := ⟨0,0,1.7⟩,aim := ⟨1,0,1.7⟩} fun _ _ => some 0.001).length == 2

/-! ## Texts and screens -/

private def texts := Texts.read [
  ("en",[("empty","Nothing here."),("idle","This does nothing."),("health","Health"),("row","{count} x {text}"),("offer","{name} offers {text}"),("coins#one","{count} coin"),
      ("coins#other","{count} coins"),("bag","Bag"),
    ("poor","You have no coin.")]),
  ("ko",[("empty","비어 있습니다."),("idle","여기서는 쓰지 않습니다."),("health","체력"),("row","{text} {count}개"),
    ("offer","{name}(이/가) {text}(을/를) 제안합니다"),("coins#other","동전 {count}개"),("bag","가방"),
    ("poor","동전이 없습니다.")])]
#guard texts.issues.isEmpty && (Texts.read [("en",[("a","{x}"),("c#other","{count}")]),("ko",[("a","{y}")])]).issues.length == 3
#guard texts.say "ko" "offer" [("name","상인"),("text","지도")] == "상인이 지도를 제안합니다" && texts.say "en" "coins" [] (some 1) == "1 coin" &&
  texts.say "en" "coins" [] (some 2) == "2 coins" &&
    texts.say "en" "none" == "[none]"
#guard particles "서울(으로/로) 부산(으로/로) 집(으로/로) (x/y)" == "서울로 부산으로 집으로 (x/y)" && form "ru" 22 == "few" && form "ko" 1 == "other"

private def hud : Leaf := {name := "hud",root := true,boxes := [
  {name := "health",x := 100,y := 60,w := 400,h := 40,widget := .bar "health"},
  {name := "coins",x := 100,y := 120,w := 300,h := 60,widget := .text "coins" [] (some (.own,.good "coin"))}]}
private def bag : Leaf := {name := "bag",boxes := [
  {name := "title",x := 200,y := 100,w := 600,h := 70,widget := .text "bag"},
  {name := "goods",x := 200,y := 200,w := 600,h := 180,widget := .list (.goods) "row" (act := some (.order "give" "{text}" (some .other)))}]}
private def offers : Leaf := {name := "offers",while_ := some (.fact "talks" "yes"),boxes := [
  {name := "offers",x := 200,y := 200,w := 900,h := 300,widget := .list (.events ["offer"]) "offer" [("name",.row,.name),("text",.row,.text)]
    (act := some (.order "accept" "" (some .row) (closes := 1))) (locks := some (.own,.good "coin","poor"))}]}
private def pages := [hud,bag,offers]
private def shop (coins : Nat) : World := {things := #[{person "a" "" ⟨0,0,1.1⟩ me with goods := [("rope",2)] ++ if coins == 0 then [] else [("coin",coins)]},
    {person "b" "" ⟨1,0,1.1⟩ with goods := [("rope",5)]},floor]}
private def visit (coins : Nat) (l : List (Float × Order)) := reel (rules ++ screens pages texts ++ script l) (shop coins) 60
private def press (t : Float) (what : String) : Float × Order := (t,{who := 0,verb := "button",what})
private def open_ (t : Float) (what : String) : Float × Order := (t,{who := 0,verb := "open",what,target := some 1})
private def offer : Float × Order := (0.1,{who := 1,verb := "offer",target := some 0,what := "3 rope for 12 coin"})
private def answers (l : Array World) : List String := (l.flatMap fun w => (w.orders.filter (·.verb == "answer")).map (·.what)).toList
private def last (l : Array World) : World := l.back?.getD {}
-- The list shows the offer, and the choice accepts it. Without a coin the row gives the reason.
#guard let l := visit 20 [offer,open_ 0.3 "offers",press 0.5 "ok",press 1 "ok"]
  answers l == ["opened","did"] && (last l).things[0]?.map (·.goods) == some [("rope",5),("coin",8)]
#guard answers (visit 0 [offer,open_ 0.3 "offers",press 0.5 "ok"]) == ["opened","refused"]
#guard let l := visit 1 [open_ 0.3 "bag",press 0.5 "down",press 0.6 "ok",press 0.7 "x",press 0.8 "back",press 0.9 "ok"]
  answers l == ["opened","moved","did","refused","closed"] && ((last l).things[1]?).any (·.count "coin" == 1)

-- An order that goes on gives one cue. An order of the page has its own sound.
#guard let l := visit 20 [offer,open_ 0.3 "offers",press 0.5 "ok"]
  begins ((cues [{on := .order "answer" "did",channel := "sound",asset := "click"},{on := .order "answer" "refused",channel := "sound",asset := "no"}]).over l) == ["click"]

-- A menu stops the game and not the players. The body hangs in the air, the clock of the game stands, and the choice still works.
private def halted := reel (rules ++ pauses (.order "page" "bag") ++ clocks ++ screens pages texts ++ script [open_ 0.5 "bag",press 1 "back"])
  {things := #[{person "a" "" ⟨0,0,9⟩ me with stats := [("clock",-1)],meters := [("clock",⟨9,9,0⟩)]},floor]} 60
#guard let at_ (k : Nat) : Float × Float := ((halted.getD k {}).thing? 0).elim (0,0) fun t => (t.at_.z,t.level "clock")
  at_ 25 == at_ 40 && (at_ 40).1 < (at_ 10).1 && (at_ 59).1 < (at_ 40).1 && ((at_ 59).2 - 8).abs < 0.06 && (halted.getD 59 {}).time > 1.47
-- A ring shows how long the player held the button. Without a hold it is not there.
#guard let p : Leaf := {name := "p",root := true,boxes := [{name := "health",x := 0,y := 0,w := 100,h := 20,widget := .ring "map"}]}
  let w (n : Float) : World := {shop 1 with orders := if n == 0 then #[] else #[{who := 0,verb := "holding",what := "map",amount := n}]}
  (draw (w 0.25) texts "en" {own := 0} p).spoken == ["Health 25"] && (draw (w 0) texts "en" {own := 0} p).elements.isEmpty

private def look : Menu.Look := Menu.Style.look {
  colors := [⟨"ink",rgb 255 255 255,"text"⟩,⟨"plate",rgb 20 20 40,"ground of a box"⟩,⟨"chosen",rgb 250 210 60,"the choice"⟩,⟨"chosenInk",rgb 10 10 20,"text on the choice"⟩,
    ⟨"full",rgb 200 60 60,"the full part"⟩,⟨"rest",rgb 60 60 60,"the empty part"⟩,⟨"back",rgb 0 0 0,"the ground"⟩]
  faces := [⟨"body",{size := 36},"all texts"⟩]}
private def moment : World × Scene := ((shop 20).ready,{own := 0,log := #[(0,{kind := "offer",who := some 1,whom := some 0,what := "3 rope for 12 coin"})]})
#guard faults pages texts look [moment] ["bag"] == ([],[]) && (faults pages texts look [moment]).2 == [.unreachable "bag"]
#guard let narrow := {hud with boxes := hud.boxes.map fun b => {b with w := 120}}; (faults [narrow] texts look [moment]).1.any fun (_,_,i) => i matches .cut ..
#guard (draw moment.1 texts "ko" moment.2 offers).spoken == ["b가 3 rope for 12 coin를 제안합니다"] && offered pages == ["give","accept"]
#guard unshown [hud] #[moment.1] 0 == ["rope"] && unshown pages #[moment.1] 0 == []
#guard (plates moment.1 {at_ := ⟨-5,0,1.7⟩,aim := ⟨0,0,1.7⟩} (.stat "walk")).map (·.1) == [0]

/-! ## Hands and the right time -/

private def player : BodyPlay.Body := {name := "p"}
private def stage (b : BodyPlay.Body := player) : World where
  tick := 1/120
  things := #[{person "a" "x" ⟨0,0,1.1⟩ [("chart","c"),("plays","computer")] with meters := [("health",⟨100,100,0⟩),("combo",⟨0,1000,0⟩),("points",⟨0,1000,0⟩)]},floor,
    hand b .left 0 ⟨0,0.2,1⟩ 1.1,hand b .right 0 ⟨0,-0.2,1⟩ 1.1 0.5,head b 0 ⟨0,0,1.6⟩ 1.1]
private def chart : Show.Chart := {name := "c",calls := #[
  {time := 1,ask := .strike "right" ⟨0.8,-0.2,0.2⟩ ⟨0,1,0⟩},{time := 1.5,ask := .strike "left" ⟨0.45,0.2,0.2⟩ ⟨0,0,-1⟩},
  {time := 2,ask := .strike "right" ⟨0.8,-0.2,0.2⟩ ⟨0,-1,0⟩},
  {time := 2.5,ask := .stay "head" ⟨0,0,0.25⟩,long := 0.5},{time := 3.5,ask := .order "sing"},{time := 4,ask := .order "hum" "" true,long := 0.5},
      {time := 5,ask := .stay "left" ⟨0.4,0.3,0.1⟩,long := 1}]}
private def judge : Judge := {worth := [[("combo",1),("points",10)],[("combo",1),("points",5)],[("combo",-1000)],[("combo",-1000),("health",-10)]],chain := [(3,2)]}
private def perform (s : Hand) (b : BodyPlay.Body := player) := reel (walk ++ limbs ++ Show.calls [chart] judge ++ performs [chart] "computer" s) (stage b) 740
private def grades (l : Array World) : List String := ((happened l).filter (·.2.kind == "call")).toList.map (·.2.what)
private def level (l : Array World) (m : String) : Float := (((last l).things[0]?).map (·.level m)).getD 0
-- A player without errors does all calls. From the fourth call on the gains are double.
#guard let l := perform .exact; grades l == List.replicate 7 "0" && level l "combo" == 7 && level l "points" == 110 && level l "health" == 100
-- Another rule can raise the gains for a time, for example for a card.
#guard level (reel (walk ++ limbs ++ Show.calls [chart] judge ++ performs [chart] "computer" .exact ++
  Rule.each "card" (·.ties.isEmpty) fun _ i _ => #[.mark {who := i,stat := "gain",times := 3}]) stage 740) "points" == 330
-- A player who lifts no arm cannot do the strikes above the shoulder. Nobody does anything without a player.
#guard (grades (perform .exact {player with raise := 0,height := 1200})).take 4 == ["miss","miss","miss","0"]
#guard let l := reel (walk ++ limbs ++ Show.calls [chart] judge) stage 740; grades l == List.replicate 7 "miss" && level l "health" == 30
#guard hurried stage.ready 0 chart == [] && (hurried stage.ready 0 {chart with calls := #[{time := 1,ask := .strike "right" ⟨0.8,-0.2,0.2⟩},
    {time := 1.1,ask := .strike "right" ⟨0.8,0.4,-0.2⟩}]}).length == 1
-- Bars of a song become calls at the right times, also after a change of the tempo. The same notes as lanes and as orders.
private def song : LaneChart.Song := {name := "s",bpm := 120,changes := [(4,60)],lead := 1000,sections := [{name := "a",beats := 8,strain := 3}],preview := (0,4)}
private def bars : Show.Chart := written song [[[{beat := 0,ask := .strike "right" ⟨0.8,-0.2,0.2⟩},{beat := 2,ask := .stay "head" ⟨0,0,0.25⟩,long := 1}]]]
#guard bars.calls.map (fun c => (c.time,c.long)) == #[(1,0),(2,0.5),(3,0),(5,1)]
private def notes : LaneChart.Chart := {song,name := "easy",level := 1,notes := [{beat := 0,lane := 0},{beat := 1,lane := 1,path := [(1,2),(2,2)]},{beat := 4,lane := 3,flick := true}]}
#guard (lanes notes).calls.map (fun c => (c.time,c.ask,c.long)) ==
  #[(1,.order "tap" "0",0),(1.5,.order "tap" "1" true,0.5),(2,.order "tap" "2" true,0.5),(3,.order "flick" "3",0)]
#guard let b : World := {stage with things := stage.things.modify 0 fun t => {t with facts := [("chart","s easy"),("plays","computer")]}}
  grades (reel (Show.calls [lanes notes] ++ performs [lanes notes] "computer" .exact) b 480) == ["0","0","0","0"]
-- The finger plan, the patterns and the difficulty of the old lane tools read the same chart. The loads of any other chart work with them too.
#guard (notes.patterns.map (·.2)) == [.slide,.flick] && (LaneChart.climbOf (loads stage.ready 0 chart)) > LaneChart.climbOf (loads stage.ready 0 (lanes notes))
-- What the body cannot do: a place out of reach, a limb that it lacks, crossed arms, and one press for two calls.
private def few (l : List (Float × Ask)) : Show.Chart := ⟨"few",(l.map fun (time,ask) => {time,ask}).toArray⟩
private def hard := few [(1,.strike "right" ⟨2,0,0⟩),(2,.stay "tail" ⟨0,0,0⟩),(3,.stay "left" ⟨0.4,-0.3,0.2⟩),(3.05,.stay "right" ⟨0.4,0.3,0.2⟩),(4,.order "hum"),(4.1,.order "hum")]
#guard beyond stage.ready 0 hard == [0,1] && beyond stage.ready 0 chart == [] && crossed stage.ready 0 hard == [(2,3)] && crossed stage.ready 0 chart == [] && doubtful hard 0.13 == [(4,5)] &&
    doubtful hard 0.04 == []
-- Somebody with one arm gets a chart that this arm can do, and without errors does all of it.
private def one : World := {stage with things := stage.things.modify 2 fun t => {t with gone := true}}
#guard let c := suited one.ready 0 chart
  (tried one 0 chart (.of "none" fun _ => #[])).1 == [1,6] && (tried one 0 c (.of "none" fun _ => #[])).1 == [] && c.calls.size ≥ 6 && c.calls.all (·.limb? != some "left") &&
      (suited stage.ready 0 chart).calls.size == 7
#guard let (bad,weary) := tried stage 0 chart (.of "none" fun _ => #[]); bad == [] && weary.length == 3 && weary.all fun (_,x) => x < 0.2
-- A child and a tall player get the same movement in their own size.
#guard let small : BodyPlay.Body := {name := "q",height := 1200}
  let w : World := {stage with things := stage.things ++ #[{person "c" "x" ⟨5,0,0.8⟩ with facts := []},{hand small .right 5 ⟨5,0,0.8⟩ 0.8 with name := "small"}]}
  let c := few [(1,.stay "right" ⟨0.75,-0.2,0.2⟩)]
  beyond w.ready 5 c == [0] && beyond w.ready 5 (fitted w.ready 0 5 c) == []
-- A hand that the device lost costs nothing, unless the game has no mercy. A late device needs a correction, and the middle error gives it.
#guard let gone : Rule Unit := .of "gone" fun w => if 0.8 < w.time && w.time < 1.2 then #[.order {who := 0,verb := "unseen",what := "right"}] else #[]
  let c : Show.Chart := {name := "c",calls := chart.calls.take 2}
  let play (m : Bool) := reel (walk ++ limbs ++ Show.calls [c] {judge with mercy := m} ++ gone) stage 240
  (grades (play true),level (play true) "health") == (["lost","miss"],90) && (grades (play false),level (play false) "health") == (["miss","miss"],80)
#guard let beats : Show.Chart := ⟨"c",(Array.range 12).map fun k => {time := 1 + k.real/4,ask := .order "sing"}⟩
  let play (late : Float) := reel (Show.calls [beats] ++ performs [beats] "computer" {Hand.exact with lean := 0.05}) {stage with things := stage.things.modify 0 fun t => {t with stats := ("late",
      late) :: t.stats}} 500
  let x := (advised (play 0) 0 10).getD 0
  (x - 0.05).abs < 0.015 && advised (play x) 0 10 == none && advised (play 0) 0 30 == none && (grades (play x)).all (· == "0") && !(grades (play 0)).all (· == "0")
-- Above the limit of a player the calls fail. An event of another rule can be a call too.
#guard let beats : Show.Chart := ⟨"c",(Array.range 40).map fun k => {time := 1 + k.real/10,ask := .order "sing"}⟩
  let misses (limit : Float) := (grades (reel (Show.calls [beats] ++ performs [beats] "computer" {Hand.exact with limit}) stage 640)).count "miss"
  misses 20 == 0 && 10 < misses 5
#guard let c := few [(1,.brings "swing" "punch" "punch" ⟨1,0,0⟩ 0),(2,.brings "swing" "kick")]
  let c := {c with name := "c"}
  grades (reel (strikes [punch] ++ Show.calls [c] ++ performs [c] "computer" .exact) stage 300) == ["0","miss"]
-- Keep a ring on a thing that runs to and fro. A ring that does not move loses it.
private def chase : Rule Unit := .each "chase" (·.kind == "ring") fun w i t => match w.thing? 1 with
  | some u => if (u.at_.x - t.at_.x).abs < 0.2 then #[] else #[.order {who := i,verb := "go",aim := ⟨if u.at_.x < t.at_.x then -1 else 1,0,0⟩}]
  | none => #[]
private def hunt (r : Rule Unit) : List String :=
  let things := #[{person "ring" "" ⟨0,0,1.1⟩ with kind := "ring",solid := false,ties := [(1,"keep",0.2)],meters := [("catch",⟨0.3,1,0⟩)],stats := [("walk",5),("slack",0.2)]},
    {person "b" "" ⟨0,0.1,1.1⟩ with solid := false,stats := [("walk",4),("dart",1)]},floor]
  (happened (reel (walk ++ keeps ++ restless ++ r) {things} 400 fun w => !w.events.isEmpty)).toList.map (·.2.kind)
#guard hunt chase == ["full"] && hunt (.of "chase" fun _ => #[]) == ["empty"]

/-! ## Numbers, captions, music, bones and advice -/

#guard [0,999,1234,12345,999999,1e6,1.239e9].map ((Form.short).say ·) == ["0","999","1.23K","12.3K","999K","1.00M","1.23B"] && (Form.short).say 1.2345e20 == "1.23e20" &&
    (Form.short).say (-2500) == "-2.50K"
#guard (Form.grouped).say 1234567 == "1,234,567" && (Form.grouped ".").say 123 == "123" && Form.clock.say 65.9 == "1:05" && Form.clock.say 3723 == "1:02:03"
#guard [0,0.01,59.01,60].map Form.countdown.say == ["0:00","0:01","1:00","1:00"] && Form.rest.say 0.2 == "1" && Form.whole.say 0.2 == "0" && Form.whole.say (0/0) == "-"
#guard [0,0.0001,0.004,0.05,0.123,0.9996,1].map Form.chance.say == ["0%","<0.1%","0.4%","5%","12%",">99.9%","100%"]
#guard value canyon texts "en" {own := 0} {count := 61} (.own,.as .countdown .count) == "1:01" && value canyon texts "en" {own := 0} {} (.own,.name) == "a"

-- A text needs its time. A new caption that pushes the old one away makes it too short, and a loud sound needs a caption.
private def spoken (gap : Float) := reel (.of "talk" fun w => if w.steps == 4 || w.steps == 4 + w.ticks gap then #[.event {kind := "said",who := some 0,what := "x"}]
    else #[]) {things := #[person "a" "" {}]} 230
#guard let table : List Row := [{on := .event "said",channel := "caption",asset := "line",lasts := 2},{on := .event "said",channel := "sound",asset := "voice",priority := 2}]
  let shown (gap : Float) (most : Nat) := (cues table [("caption",most)]).over (spoken gap)
  let say (n : Nat) (_ : Cue) : String := "".pushn 'a' n
  hasty (spoken 3) (shown 3 1) (say 30) == [] && (hasty (spoken 3) (shown 3 1) (say 60)).length == 2 && (hasty (spoken 1) (shown 1 9) (say 30)) == [] &&
  (crowds (spoken 1) (shown 1 9) {most := 1}).length == 1 && crowds (spoken 1) (shown 1 9) == [] &&
  silent (shown 3 1) == [] && silent ((cues (table.drop 1)).over (spoken 3)) == ["voice"] && ({} : Reader).needs "안녕하세요 여러분 반갑습니다" > ({} : Reader).needs "aaaaaaaaaaaaaaa"

-- The tune changes only on a bar, both sound in the fade, and the old tune goes on at its place.
private def tunes (least : Float := 0) : List Tune := [{name := "fight",on := .order "punch",bpm := 120,least,fade := 0.25,layers := [("drums",.order "sing")]},
    {name := "calm",on := .no (.order "fly"),bpm := 120,resumes := true,fade := 0.25}]
private def evening (least : Float := 0) : Array World × Array (List Sounding) :=
  let l := reel (.of "a" fun w => if 1.2 < w.time && w.time < 2.6 then #[.order {who := 0,verb := "punch"}] else #[]) {things := #[person "a" "" {}]} 260
  (l,(music (tunes least) 0).over l)
#guard let (l,m) := evening
  let at_ (k : Nat) := (m.getD k []).map fun s => (s.name,(s.place*40).round/40)
  let c := changes tunes l m
  at_ 40 == [("calm",1)] && at_ 80 == [("calm",2)] && c.map (·.2) == ["fight","calm"] && c.all (fun (t,_) => (t/2 - (t/2).round).abs*2 < 0.06) &&
  (m.getD 84 []).length == 2 && (at_ 200).map (·.1) == ["calm"] && (at_ 200).all (·.2 < 3.2) && m.all fun s => 0.99 < (s.foldl (fun (x : Float) s => x + s.volume*s.volume) 0) || s.length < 2
#guard let (l,m) := evening 5; (changes (tunes 5) l m).map (·.2) == ["fight"]
#guard let t : Tune := {name := "x",on := .stat "a",bpm := 60,beats := 3}; [t.wait .bar 0,t.wait .bar 1,t.wait .beat 1.25,t.wait .now 1.3,t.wait .bar 3] == [0,2,0.75,0,0]

-- The elbow bends toward the pole and the lengths stay. A goal too far gives a straight arm.
#guard let (e,h) := bend {} ⟨0.5,0,0⟩ 0.3 0.4 ⟨0,0,-1⟩; about h ⟨0.5,0,0⟩ 1e-6 && e.z < -0.1 && (e.length - 0.3).abs < 1e-6 && ((h - e).length - 0.4).abs < 1e-6
#guard let (e,h) := bend {} ⟨2,0,0⟩ 0.3 0.4 ⟨0,0,-1⟩; about h ⟨0.7,0,0⟩ 1e-6 && about e ⟨0.3,0,0⟩ 1e-4 && about (bend {} ⟨0.01,0,0⟩ 0.3 0.4 ⟨0,0,1⟩).2 ⟨0.1,0,0⟩ 1e-6
#guard let tail : List Vec := [{},⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩]
  let l := chain tail ⟨1,1.5,0.5⟩
  about (l.getLastD {}) ⟨1,1.5,0.5⟩ 0.002 && l.head? == some {} && (l.zip (l.drop 1)).all (fun (a,b) => ((b - a).length - 1).abs < 1e-6) &&
      (((chain tail ⟨9,0,0⟩).getLastD {}).length - 3).abs < 0.01 && chain [] {} == []
#guard let w := ({things := #[floor,block "step" ⟨1,0,0.15⟩ ⟨1,1,0.3⟩]} : World).ready
  (plant w ⟨1,0,0⟩ fun _ => false).any (fun (p,n) => about p ⟨1,0,0.3⟩ && about n ⟨0,0,1⟩) && (plant w ⟨0,0,0.2⟩ fun _ => false).any (fun (p,_) => p.z.abs < 1e-6) &&
      (plant w ⟨0,0,3⟩ fun _ => false).isNone

-- Somebody who taps slowly and holds briefly: the recordings give a hold time between the two, and the time between two taps.
private def taps (l : List (Float × Float)) (means : List String) : Trial := ⟨(l.flatMap fun (a,b) => [e "pad" "b" a,e "pad" "b" b false]).toArray,means⟩
private def tries : List Trial := [taps [(0.2,0.42)] ["open"],taps [(0.2,0.75)] ["map"],taps [(0.3,0.5),(1,1.6)] ["open","map"]]
#guard let l := scores (fun x => {name := "pad",devices := ["pad"],bindings := [{control := "b",verb := "map",on := .hold x},{control := "b",verb := "open",on := .tap}]}) [0.1,0.2,0.3,0.4,0.5,0.6,
    0.7] tries
  (advice l).any (fun (x,n) => 0.25 < x && x < 0.55 && n == 0) && (l.head?.any (0 < ·.2)) && (l.getLast?.any (0 < ·.2))
#guard advice [] == none && advice [(1,3),(2,1),(3,1),(4,1),(5,2),(6,1)] == some (3,1) && gaps ["a","b"] ["b","c"] == 2 && gaps [] ["a"] == 1

-- A player changes keys. A free key takes the verb alone, a used key gives its verbs back, and a key that is held for others changes places everywhere. Locks hold, and no verb gets lost.
#guard let at_ (s : Option Scheme) (v : String) := (s.map fun s => (s.bindings.filter (·.verb == v)).map (·.control)).getD []
  let free := pad.rebind "jump" "a" "rb"
  let used := pad.rebind "jump" "a" "x"
  let held := pad.rebind "jump" "a" "lb"
  at_ free "jump" == ["rb"] && at_ free "punch" == ["x"] && at_ used "jump" == ["x"] && at_ used "punch" == ["a"] && at_ used "kick" == ["a"] && at_ held "jump" == ["lb"] &&
  held.any (fun s => s.bindings.any fun b => b.verb == "kick" && b.with_ == ["a"]) && (pad.rebind "jump" "a" "x" ["punch"]).isNone && (pad.rebind "jump" "a" "x" ["x"]).isNone &&
      (pad.rebind "jump" "q" "x").isNone
-- The new key belongs to another verb in a context. There the moved verb would get lost, so both keys change places everywhere.
#guard let s : Scheme := {name := "pad",devices := ["pad"],bindings := [{control := "a",verb := "horn"},{control := "b",verb := "leave",context := "rides"},{control := "c",verb := "wave"}]}
  let t := s.rebind "horn" "a" "b"
  t.any (fun t => (t.verbs "rides").contains "horn" && (t.verbs "rides").contains "leave" && t.bindings.map (·.control) == ["b","a","c"]) && s.verbs "rides" true == ["leave"] &&
  (s.rebind "horn" "a" "b" [] ["rides"]).any (fun t => t.bindings.map (·.control) == ["b","b","c"])
#guard let s := four.rebind "go" "w" "up"; s.any (·.bindings.any (·.on == .cross "up" "s" "a" "d")) && (four.rebind "go" "w" "s").any (·.bindings.any (·.on == .cross "s" "w" "a" "d"))
-- Better times: the second caption waits until the first one is read. With two places it need not wait.
#guard let shown := (cues [{on := .event "said",channel := "caption",asset := "line",lasts := 1}]).over (spoken 1)
  let say (_ : Cue) : String := "".pushn 'a' 34
  let times (n : Nat) := (retimed shown say {most := n}).map fun (c,a,b) => ((a - c.start).round,(b - a).round)
  times 1 == [(0,2),(1,2)] && times 2 == [(0,2),(0,2)] && (retimed shown (fun _ => "a") {most := 1}).all (fun (_,a,b) => (b - a - 1).abs < 0.03)
-- An arm with limits: straight is not allowed, a hand at the shoulder is too near, and a goal behind is too far to the side.
#guard let arm : Limb := {a := 0.3,b := 0.3,least := 60,most := 170,way := ⟨1,0,0⟩,half := 90}
  arm.strains {} ⟨0.5,0,0⟩ == [] && (arm.span 60 - 0.3).abs < 1e-6 && (arm.strains {} ⟨0.599,0,0⟩).any (· matches .far _) &&
      (arm.strains {} ⟨0.2,0,0⟩).any (fun | .near x => (x - 0.1).abs < 1e-6 | _ => false) &&
  (arm.strains {} ⟨-0.4,0.4,0⟩).any (fun | .side x => (x - 45).abs < 1e-3 | _ => false)

/-! ## On the other side of a planet -/

private def planet : World := {gravity := 0,wells := [{at_ := {},radius := 50}],things := #[{name := "ball",parts := #[{shape := .ball 50}]},
  {person "a" "x" ⟨0,0,-51.1⟩ me with frame := upright ⟨0,0,-51.1⟩ 0 ⟨0,0,-1⟩},hand player .right 1 ⟨0,0,-51⟩ 1.1]}
#guard let s : Scheme := {name := "pad",devices := ["pad"],bindings := [{control := "left",verb := "go",on := .stick,aim := .stick},{control := "right",verb := "look",on := .turn 180}]}
  let l := reel (walk ++ limbs ++ input [s] (recorded #[e "pad" "right" 0.5 true ⟨0.5,0,0⟩,e "pad" "right" 1 true {},e "pad" "left" 1 true ⟨0,1,0⟩])) planet 120
  let w := l.back?.getD {}
  let at_ (i : Id) : Vec := ((w.thing? i).map (·.at_)).getD {}
  let v := (((camera {rig := .behind} (playerAnd 0)).over l).back?.bind (·.view)).getD default
  -- The body walks along the ground. The camera stands outside of the planet and sees it, and the hand hangs toward the ground.
  ((at_ 1).length - 51.1).abs < 0.3 && 5 < (at_ 1 - ⟨0,0,-51.1⟩).length && (at_ 1).length < v.at_.length && shows w v 1 &&
      (v.place? (at_ 1 + ⟨0,0,-1⟩)).any (fun x => ((v.place? (at_ 1)).any fun y => y.2 < x.2)) && (at_ 2).length < (at_ 1).length + 0.3 && (at_ 2 - at_ 1).length < 1

/-! ## All of them on a ship at sea

Three sides fight on the deck. The player uses a pad, trades through a page, steers, and falls into the water. The cues, the animations, the camera and the ear know nothing about ships. -/

private def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩},{shape := .box ⟨0.2,4,2⟩,frame := {at_ := ⟨2,0,2⟩}}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]
private def sea : World where
  things := #[{person "a" "x" ⟨-3,0,2.7⟩ me with goods := [("coin",20)]},ship,person "b" "y" ⟨-1.7,0,2.7⟩,person "c" "z" ⟨-3,-1.3,2.7⟩,
    {person "d" "" ⟨-4,1,2.7⟩ with goods := [("rope",5)]}]
  areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}]
private def tape : Array Show.Input := #[e "pad" "x" 0.5,e "pad" "x" 0.6 false,e "pad" "a" 1.6,e "pad" "a" 1.7 false,e "pad" "b" 2,e "pad" "b" 2.1 false,e "pad" "left" 2.3 true ⟨0,1,0⟩,
  e "pad" "left" 9 false,e "pad" "b" 9.2,e "pad" "b" 9.9 false,e "pad" "left" 10 true ⟨-1,0,0⟩]
private def deed : Rule Unit := script [(1,{who := 4,verb := "offer",target := some 0,what := "3 rope for 12 coin"}),(1.2,{who := 0,verb := "open",what := "offers"}),
    (1.3,{who := 2,verb := "punch",aim := ⟨-1,0,0⟩})]
private def voyage := reel (rules ++ input [pad] (recorded tape) contexts ++ screens pages texts ++ deed) sea 600
private def other := reel (deed ++ screens pages texts ++ input [pad] (recorded tape) contexts ++ rules) sea 600
#guard let w := last voyage
  let at_ (i : Id) : Vec := ((w.thing? i).map (·.at_)).getD {}
  -- The blow hit the enemy at once. The button `a` in the page took the offer and was no jump. The ship went away with the crew, and the player swims beside it.
  ((w.thing? 2).any (·.level "health" == 90)) && ((w.thing? 0).any fun t => t.goods == [("coin",8),("rope",3)] && t.level "health" == 90) &&
  !(happened voyage).any (·.2.kind == "jump") && 10 < (at_ 1).x && ((at_ 4).x - (at_ 1).x + 4).abs < 0.3 && (at_ 0).z < 1 && 2 < ((at_ 0) - (at_ 1)).flat.length
-- The order of the rules makes no difference.
#guard (last voyage).things == (last other).things
-- Cues, poses, pictures and sounds of the same run stand side by side.
private def swims : List Clip := [{name := "sit",on := .fixed},{name := "swim",on := .both (.inside "water") (.no .stands)}] ++ clips
#guard let l := (cues table ++ (figures swims ++ camera {rig := .behind} (playerAnd 0))).over voyage
  let poses := (l.toList.filterMap fun (_,p,_) => (p.getD 0 none).map (·.clip)).eraseDups
  has poses ["punch","hurt","stand","sit","swim"] && has (begins (l.map (·.1))) ["whoosh","thud"] &&
      (pictures voyage (l.map (·.2.2)) (playerAnd 0)).all fun | .lost .. | .swapped _ => false | _ => true
#guard let w := last voyage
  let at_ : Vec := ((w.thing? 1).map (·.at_)).getD {} + ⟨0,0,3⟩
  let c : Cue := {row := 0,channel := "sound",asset := "horn",start := 0,stop := none,at_,follows := some 1,who := none,whom := none,strength := 1,priority := 1,what := ""}
  (mix w {} (ear ((((w.thing? 0).map (·.at_)).getD {}) + ⟨0,0,3⟩)) (some 0) (fun _ => 90) #[c]).length == 1
