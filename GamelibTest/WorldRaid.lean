import Gamelib.World
import Gamelib.World.Rules.PeopleRaid
import Gamelib.World.Rules.PeopleGroups
import Gamelib.World.Rules.FightMind
import Gamelib.World.Rules.FightEffect
import Gamelib.World.Rules.FightBody
import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.MatterCells

/-! A group battle from the queue to its end, with the rules for groups, skills, effects, blows, feelings and people who are down in one list. Small cases test each warning and each choice of a
computer player. The battles are samples with fixed seeds and no proof about all battles. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People Gamelib.World.Rules.Fight Gamelib.World.Rules.Turns
open Blockout (Vec)

private def floor : Thing := {name := "floor",frame := {at_ := ⟨0,0,-0.5⟩},parts := #[{shape := .box ⟨200,200,1⟩}]}
private def body (name side mind : String) (at_ : Vec) (health : Float := 100) (stats : List (String × Float) := []) (r : Float := 0.3) : Thing where
  name
  side
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule r 1.4,grip := 0}]
  frame := {at_}
  stats := stats ++ [("walk",5)]
  meters := [("health",⟨health,health,0⟩),("mana",⟨100,100,0⟩)]
  facts := [("mind",mind)]
private def get (w : World) (i : Id) : Thing := w.things.getD i {name := ""}
private def log (r : Rule α) (w : World) (ticks : Nat) : Array Event := (World.record r w ticks).2.map (·.2)
private def saw (l : Array Event) (kind what : String) : Bool := l.any fun e => e.kind == kind && e.what == what

/-! ## Warnings -/

private def moves : List Omen := [{name := "stomp",sign := .around,first := 1,warn := 1,harm := 30,radius := 4},
  {name := "breath",sign := .front,first := 4,warn := 1,harm := 30,radius := 9,width := 90},
  {name := "fall",sign := .share,first := 7,warn := 1,harm := 90,radius := 20},{name := "pit",sign := .mark,first := 10,warn := 1,harm := 10,radius := 2,count := 3,pool := some ("fire",2)},
  {name := "hymn",sign := .all,first := 14,warn := 2,harm := 50,stops := true},{name := "rage",sign := .self,first := 1,warn := 0,health := (0,0.5),gives := ["rage"]},
  {name := "eggs",sign := .call,first := 18,calls := [(body "imp" "" "" {},2)]}]
private def den (part : Float := 1) : World :=
  let boss := body "boss" "red" "" ⟨0,0,1.1⟩ 1000
  {tick := 0.1,things := #[floor,{boss with facts := [("moves","ogre")],meters := [("health",⟨1000*part,1000,0⟩)]},body "a" "blue" "" ⟨3,0,1.1⟩,body "b" "blue" "" ⟨0,7,1.1⟩,
    body "c" "blue" "" ⟨-7,0,1.1⟩]}
private def health (ticks : Nat) (r : Rule α) : List Float := let w := World.run (omens [("ogre",moves)] ++ r) den ticks; [2,3,4].map fun i => (get w i).level "health"
private def nothing : Rule Unit := .of "nothing" fun _ => #[]
-- The circle hits the near one, the slice the one in front, and all three share the third harm.
#guard health 15 nothing == [100,100,100] && health 30 nothing == [70,100,100] && health 60 nothing == [40,100,100] && health 90 nothing == [10,70,70] && health 120 nothing == [0,60,60]
#guard let w := World.run (omens [("ogre",moves)]) den 115; w.areas.size == 3 && (World.run (omens [("ogre",moves)]) den 140).areas.isEmpty
-- A cleared cast stops the move, but not before the warning.
private def hush (at_ : Nat) : Rule Unit := .of "hush" fun w => if w.steps == at_ then #[.learn 1 "casting" ""] else #[]
#guard health 175 nothing == [0,10,10] && health 175 (hush 150) == [0,60,60] && health 175 (hush 120) == [0,10,10] && saw (log (omens [("ogre",moves)] ++ hush 150) den 170) "stopped" "hymn"
-- Phases go by the health, and called things join the side.
#guard saw (log (omens [("ogre",moves)]) (den 0.4) 30) "inflict" "rage" && !saw (log (omens [("ogre",moves)]) den 30) "inflict" "rage"
#guard let w := World.run (omens [("ogre",moves)]) den 210; w.things.size == 7 && (get w 6).side == "red"
-- The text of a warning can be read again.
#guard let w := World.run (omens [("ogre",moves)]) den 15; (omensOf 1 (get w 1)).map (fun z => (z.sign,z.radius,z.ends)) == [(.around,4,2)] && (Warned.read? 1 "3/x").isNone

-- A circle that one can leave is a threat for all to see. A slice is not, and after the harm the row is gone.
#guard let t (n : Nat) := (World.run (omens [("ogre",moves)]) den n).threats; (t 15).map (·.radius) == #[4] && (t 30).isEmpty && (t 45).isEmpty
-- The one with the carried circle leaves its friend, and both come together in a circle that they share.
private def pair_ (s : Sign) : World :=
  let boss := body "boss" "red" "" ⟨0,0,1.1⟩ 1000
  {tick := 0.1,things := #[floor,{boss with facts := [("moves","ogre")]},body "a" "blue" "p" ⟨6,0,1.1⟩,body "b" "blue" "p" ⟨6,if s == .share then 6 else 1,1.1⟩]}
private def apart (s : Sign) : Float :=
  let w := World.run (omens [("ogre",[{name := "x",sign := s,first := 0.5,warn := 3,radius := 4}])] ++ partners [{name := "p",talents := [],near := 9,misses := 0}] ++ walk) (pair_ s) 33
  ((get w 2).at_ - (get w 3).at_).length
#guard 3.5 < apart .carry && apart .share < 4

/-! ## A battle -/

private def enemies : Text.Test := .foe .it .user
private def friends : Text.Test := .friend .it .user
private def hate (x : Float) : Text.Act := .tie (.all enemies) .user "hate" x
private def book : List Skill := [
  {name := "shout",target := some enemies,reach := 15,cool := 6,does := [.event "taunt" (whom := some .target)]},{name := "bash",target := some enemies,reach := 2,does := [.hit .target 4]},
  {name := "wall",cool := 15,does := [.event "inflict" (whom := some .user) (what := "wall")]},
  {name := "mend",target := some friends,reach := 15,windup := 1,costs := [.meter .user "mana" 10],does := [.fill .target "health" 45,hate 5]},
  {name := "arrow",target := some enemies,reach := 15,does := [.hit .target 10]},{name := "hush",target := some enemies,reach := 15,cool := 12,does := [.learn .target "casting" ""]}]
private def talents (kind : String) : List Talent := match kind with
  | "guard" => [{verb := "shout",use := .taunt,reach := 14,every := 6},{verb := "wall",use := .shield,wide := true,every := 15},{verb := "bash",reach := 1.8}]
  | "healer" => [{verb := "mend",use := .heal,reach := 14,below := 0.85,cast := 1,price := some ("mana",10)},{verb := "arrow",reach := 12}]
  | _ => [{verb := "hush",use := .stop,reach := 14,every := 12},{verb := "arrow",reach := 12}]
private def players (good : Bool) : List Partner := ["guard","healer","archer"].map fun n =>
  let near := if n == "guard" then 1.2 else 9
  {name := n,talents := talents n,defends := n == "guard",near,react := if good then 0.6 else 1.8,misses := if good then 0.02 else 0.6,idles := if good then 0.02 else 0.5,
    knows := if good then 0.95 else 0.1,fears := ["fire"]}
private def ogre : List Omen := [{name := "stomp",sign := .around,first := 6,every := 12,warn := 2.4,harm := 90,radius := 5},
  {name := "scream",sign := .all,first := 10,every := 16,warn := 2.4,harm := 70,stops := true},
  {name := "pit",sign := .mark,first := 9,every := 12,warn := 2,harm := 50,radius := 3,count := 2,pool := some ("fire",5)},{name := "quake",sign := .all,first := 8,every := 10,harm := 27},
  {name := "end",sign := .self,first := 110,warn := 0,gives := ["rage"]}]
private def boss : Pilot := {name := "ogre",tricks := [{verb := "club",far := 1.5,every := 2}],spite := 1,dodge := 0,guard := 0,slip := 0}
private def club : Attack := {verb := "club",amount := 60,reach := 2,windup := 0.3,recovery := 0.5}
private def states : List Effect := [{name := "rage",time := 1000,mods := [("power",10,0)]},{name := "wall",time := 4,mods := [("take",0.5,0)]}]
/-- The players wait in a queue, and its match gives each one its part. -/
private def lobby : Queue := {name := "den",sides := 1,roles := [("guard",1),("healer",1),("archer",3)],does := fun w teams => teams.flatten.map fun i => .learn i "mind" (get w i).kind}
private def waits : Rule Unit := .of "waits" fun w => if w.steps != 1 then #[] else w.things.zipIdx.filterMap fun (t,i) =>
  if t.side == "blue" then some (.order {who := i,verb := "queue",what := s!"den:{t.kind}"}) else none
private def all_ (good : Bool) (change : Partner → Partner := id) (moves : List Omen := ogre) := waits ++ queues [lobby] ++ partners ((players good).map change) ++ omens [("ogre",moves)] ++
  skills book ++ fighters [boss] ++ strikes [club] ++ hates ++ effects states ++
  downs ++ Matter.hazards [("fire",10,"fire")] ++
  walk ++ mortal "blood" ++ Rule.of "mana" (fun w => w.things.mapIdx fun i _ => .fill i "mana" (2*w.tick)) ++
    Rule.of "end" fun w => if (w.thing? 1).any (·.level "health" ≤ 0) then #[.remove 1] else #[]
private def battle (seed : Nat) (team : List String) (queued : Bool := false) : World :=
  let big := body "boss" "red" "ogre" ⟨0,0,1.6⟩ 2200 [("power",1)] 0.8
  {tick := 0.1,seed,things := #[floor,{big with facts := [("mind","ogre"),("moves","ogre")]}] ++ (team.toArray.mapIdx fun i n =>
    let t := body s!"p{i}" "blue" (if queued then "" else n) ⟨-8,2*i.real - 4,1.1⟩ (if n == "guard" then 400 else 100) ([("downs",1)] ++ if n == "guard" then [("take",0.3),("threat",5)] else [])
    {t with kind := n})}
private def over (w : World) : Bool := (w.thing? 1).isNone || (w.things.extract 2 w.things.size).all fun t => t.gone || t.level "health" ≤ 0
private def wins (good : Bool) (team : List String) (n : Nat := 12) : Nat := (List.range n).countP fun k => ((World.run (all_ good) (battle k team) 1500 over).thing? 1).isNone
private def five := ["guard","healer","archer","archer","archer"]
-- Good players win nearly always. Bad habits, a group without a guard and one without a healer lose, and each player gets the part from the queue.
#guard 11 ≤ wins true five
#guard wins false five ≤ 1
#guard wins true ["archer","healer","archer","archer","archer"] ≤ 1
#guard wins true ["guard","archer","archer","archer","archer"] ≤ 1
#guard let w := World.run (all_ true) (battle 1 five true) 1500 over; (w.thing? 1).isNone && (get w 2).fact? "mind" == some "guard"

/-! ## Tasks of a group -/

-- One scream after the other: players who share the task stop nearly all of them, and players who all shout at once stop one in three.
private def choir : List Omen := [{name := "scream",sign := .all,first := 6,every := 5,warn := 3,harm := 45,stops := true}]
private def screams (splits : Bool) : Nat × Nat :=
  let l := log (all_ true ({· with splits}) choir) (battle 3 five) 360
  (l.countP fun e => e.kind == "stopped",l.countP fun e => e.kind == "burst")
#guard let (a,b) := screams true; let (c,d) := screams false; 5 ≤ a && b == 0 && c ≤ 2 && 4 ≤ d
-- A strong skill waits for the strong blow. Without this moment the small one draws it out. The numbers are the roars, and those with a wall before them.
private def storm : List Omen := [{name := "hum",sign := .all,first := 5,every := 12,warn := 2,harm := 5},{name := "roar",sign := .all,first := 11,every := 24,warn := 2,harm := 60}]
private def walls (m : Moment) (spare : Float := 1e9) : Nat × Nat :=
  let change (p : Partner) : Partner := {p with knows := 1,talents := p.talents.map fun k => if k.use == .shield then {k with moment := m,spare} else k}
  let l := (World.record (all_ true change storm) (battle 3 five) 650).2.toList
  let roars := l.filterMap fun (t,e) => if e.kind == "burst" && e.what == "roar" then some t else none
  (roars.length,roars.countP fun t => l.any fun (u,e) => e.kind == "inflict" && e.what == "wall" && u < t && t < u + 4)
#guard walls .any == (2,0) && walls (.warned ["roar"]) == (2,2)
-- A player who has waited for the spare time uses the skill for the small blow after all.
#guard (walls (.warned ["roar"]) 3).2 < 2
-- Each defender goes to another loose enemy, and each of the two skills that wait for a mark or a wound comes only then.
private def imps (splits : Bool) : List (Option Id) :=
  let imp (n : String) (at_ : Vec) : Thing := {body n "red" "" at_ with ties := [(5,"hate",5)]}
  let w : World := {tick := 0.1,things := #[floor,imp "x" ⟨4,0,1.1⟩,imp "y" ⟨7,0,1.1⟩,body "a" "blue" "g" ⟨0,1,1.1⟩,body "b" "blue" "g" ⟨0,-1,1.1⟩,body "c" "blue" "" ⟨-3,0,1.1⟩]}
  let p : Partner := {name := "g",talents := [{verb := "shout",use := .taunt,reach := 14,every := 6}],defends := true,knows := 1,splits}
  let r := partners [p]
  (r.act w (r.start w)).1.toArray.flatMap (·.2) |>.toList.filterMap fun | .order o => if o.verb == "shout" then some o.target else none | _ => none
#guard imps true == [some 1,some 2] && imps false == [some 1,some 1]
private def strikes_ (m : Moment) (stats : List (String × Float)) (part : Float) : Bool :=
  let x := {body "x" "red" "" ⟨1.5,0,1.1⟩ with stats,meters := [("health",⟨100*part,100,0⟩)]}
  let r := partners [{name := "g",talents := [{verb := "smite",moment := m}]}]
  let w : World := {tick := 0.1,things := #[floor,x,body "a" "blue" "g" ⟨0,0,1.1⟩]}
  (r.act w (r.start w)).1.toArray.flatMap (·.2) |>.any fun | .order o => o.verb == "smite" | _ => false
#guard strikes_ (.weak "open") [("has:open",1)] 1 && !strikes_ (.weak "open") [] 1 && strikes_ (.low 0.3) [] 0.2 && !strikes_ (.low 0.3) [] 0.5 && !strikes_ (.rally "drum") [] 1
