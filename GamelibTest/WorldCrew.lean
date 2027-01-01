import Gamelib.World
import Gamelib.World.Check.Game
import Gamelib.World.Rules.FightBody
import Gamelib.World.Rules.FightWay
import Gamelib.World.Rules.PeopleVotes
import Gamelib.World.Rules.PeopleTalk
import Gamelib.World.Rules.PeopleWork
import Gamelib.World.Rules.TurnsSkill

/-! A whole game with secret roles in one world with bodies: a crew works in four rooms around a hall, one of them is a shade who strikes where nobody looks, and a found body calls all to a talk and a
vote. The rules for work, roles, skills, people who are down, witnesses, talk, suspicion and votes come from the library. Only the map, the walk from room to room and the alarm are written here, so
this file shows how to build such a game.

The games are samples with fixed seeds. They say nothing about people who play. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People Gamelib.World.Rules.Fight Gamelib.World.Rules.Turns Gamelib.World.Check
open Blockout (Vec)

/-! ## The map: a hall, and two rooms on each side with a door to it -/

private def block (name : String) (at_ size : Vec) (stats : List (String × Float) := []) : Thing := {name,frame := {at_},parts := #[{shape := .box size}],stats}
private def walls : List Thing :=
  [block "south" ⟨0,-8,1.5⟩ ⟨24,0.3,3⟩,block "north" ⟨0,8,1.5⟩ ⟨24,0.3,3⟩,block "west" ⟨-12,0,1.5⟩ ⟨0.3,16,3⟩,block "east" ⟨12,0,1.5⟩ ⟨0.3,16,3⟩,
    block "between" ⟨0,5,1.5⟩ ⟨0.3,6,3⟩,block "between" ⟨0,-5,1.5⟩ ⟨0.3,6,3⟩] ++
  ([-2,2] : List Float).flatMap fun y => [block "wall" ⟨-9.5,y,1.5⟩ ⟨5,0.3,3⟩,block "wall" ⟨0,y,1.5⟩ ⟨10,0.3,3⟩,block "wall" ⟨9.5,y,1.5⟩ ⟨5,0.3,3⟩]
private def stations : List Thing := [block "wires" ⟨-10,6,0.5⟩ ⟨1,1,1⟩ [("wires",1)],block "pump" ⟨10,6,0.5⟩ ⟨1,1,1⟩ [("pump",1)],block "scan" ⟨-10,-6,0.5⟩ ⟨1,1,1⟩ [("scan",1)],
  block "fuel" ⟨10,-6,0.5⟩ ⟨1,1,1⟩ [("fuel",1)]]
private def people : Nat := 6
private def first : Id := 1
/-- The ship is the thing 0 and the group of all. The people follow, and then the map. -/
private def ship (seed : Nat) : World :=
  {tick := 0.1,seed,things := #[{name := "ship",facts := [("phase","work")]}] ++ ((Array.range people).map fun i =>
    {name := s!"p{i+1}",kind := "person",mass := 70,upright := true,legs := 0.4,parts := #[{shape := .capsule 0.3 1.1,grip := 0}],frame := {at_ := ⟨2*i.toFloat-5,0,0.9⟩},ties := [(0,"member",1)],
      stats := [("walk",3),("voter",1),("downs",1)],meters := [("health",⟨100,100,0⟩)]}) ++ stations.toArray ++ walls.toArray ++ #[block "floor" ⟨0,0,-0.5⟩ ⟨40,40,1⟩]}

/-! ## The rules -/

private def jobs : List Task := ["wires","pump","scan","fuel"].map fun n =>
  {name := n,seconds := 5,place := n,reach := 1.2,daily := 4,gives := [("job",1)],who := fun w i => (w.thing? i).any (·.fact? "team" == some "crew")}
private def cards (shades : Nat) : List Role := (if shades == 0 then [] else [{name := "shade",team := "shades",count := shades,stats := [("lies",1)]}]) ++
  [{name := "worker",team := "crew",count := 0}]
private def stab : Skill := {name := "stab",target := some .yes,reach := 1.5,cool := 20,does := [.hit .target 1000]}
private def works (w : World) : Bool := (w.thing? 0).any (·.fact? "phase" == some "work")
private def up (w : World) (i : Id) : Bool := (w.thing? i).any fun t => t.kind == "person" && 0 < t.level "health" && w.stat i "downed" ≤ 0
private def crewOf (w : World) : List Id := (List.range' first people).filter (up w)
private def team (w : World) (i : Id) : String := ((w.thing? i).bind (·.fact? "team")).getD ""

/-- Where somebody goes, by which way, and until when it stands there. -/
private structure Trip where
  who : Id
  goal : Id
  way : List Vec
  stays : Float := 0
/-- All walk from station to station. A worker can do each work four times. The shade only stands there for a while, and after ten seconds strikes somebody near if it sees and hears nobody else. A
`careless` shade does not look around. -/
private def minds (careless : Bool) : Rule (List Trip) := .keep "minds" (fun _ => []) fun w s => if !works w then (#[],[]) else Id.run do
  let mut out := #[]
  let mut next := []
  let mut dice := w.dice "minds"
  for i in crewOf w do
    let some t := w.thing? i | continue
    if (t.fact? "doing").any (· != "") || team w i == "" then continue
    let shade := team w i == "shades"
    if shade && 10 < w.time then
      let seen := (crewOf w).filter fun j => j != i && (close w i j 5 || w.sees i j 14)
      if let some j := seen.find? fun j => team w j == "crew" && close w i j 1.2 && (careless || seen.length == 1) then out := out.push (.order {who := i,verb := "stab",target := some j})
    let mut trip := s.find? (·.who == i)
    if trip.any fun x => 0 < x.stays && x.stays ≤ w.time then trip := none
    if trip.isNone then
      let open_ := (jobs.filter fun k => shade || k.did w t < k.daily).filterMap fun k => w.find? k.name
      let (j?,d) := pick dice open_.toArray
      dice := d
      if let some j := j? then
        let feet (p : Vec) : Vec := {p with z := 0}
        let goal := ((w.thing? j).map (·.at_)).getD {}
        trip := some {who := i,goal := j,way := ((legs w i).way w (feet t.at_) (feet (goal.scale 0.86))).1.toList}
    let some x := trip | continue
    if close w i x.goal 0.9 then
      if shade then next := {x with stays := if 0 < x.stays then x.stays else w.time + 5} :: next
      else out := out.push (.order {who := i,verb := "do",what := named w x.goal,target := some x.goal})
    else
      let way := x.way.dropWhile fun p => (p - t.at_).flat.length < 0.5
      if let some p := way.head? then
        out := out.push (.order {who := i,verb := "go",aim := (p - t.at_).flat.unit})
        next := {x with way} :: next
  return (out,next)

/-- Somebody who sees a body on the floor calls all to a vote. It suspects the ones that it sees near the body. The dead are no members any more. After the vote the work goes on. -/
private def alarm : Rule Unit := .of "alarm" fun w => Id.run do
  let mut out := #[]
  for e in w.events do
    if e.kind == "downed" then if let some i := e.who then out := out.push (.tie i 0 "member" (-1))
    if e.kind == "voted" then out := out.push (.learn 0 "phase" "work")
  if works w then
    let bodies := (List.range' first people).filter fun i => (w.thing? i).any fun t => 0 < w.stat i "downed" && t.tie 0 "member" ≤ 0
    let found := (crewOf w).findSome? fun i => if team w i == "shades" then none else (bodies.find? fun j => w.sees i j 8).map (i,·)
    if let some (i,j) := found then
      out := out ++ #[.event {kind := "found",who := some i,whom := some j},.learn 0 "phase" "talk",.order {who := 0,verb := "convene",target := some 0,what := "out",amount := 15}]
      for k in crewOf w do if k != i && w.sees i k 12 && close w j k 8 then out := out.push (.tie i k "suspect" 5)
      for b in bodies do out := out.push (.remove b)
  return out
private def begins : Rule Unit := .of "begins" fun w => if w.steps == 0 then #[.order {who := 0,verb := "cast",target := some 0}] else #[]
private def outs : Motion := {name := "out",people := true,does := fun _ _ r => match r.toNat? with | some i => [.remove i] | none => []}
private def rules_ (careless : Bool) (shades : Nat) (watch : Bool) := begins ++ roles (cards shades) ++ minds careless ++ tasks jobs ++ skills [stab] ++ downs {time := 1e6,alone := false} ++ alarm ++
  witnesses (if watch then [{kind := "downed",far := 12,learns := fun _ e => e.whom.map fun k => (s!"team:{k}","shades")}] else []) ++
  schemers [] works ["shades"] "ship" ++ talk {reach := 60,apart := 0} ++ suspicions ["shades"] ++ voters "out" ["shades"] (wait := 3) ++ votes [outs] ++ walk
private def jobsDone (w : World) : Nat := (List.range' first people).foldl (fun n i => n + ((w.things[i]?).map (·.count "job")).getD 0) 0
private def over (shades : Nat) (w : World) : Option (List String) :=
  let (bad,good) := (crewOf w).partition (team w · == "shades")
  if w.steps < 5 then none else if bad.isEmpty && 0 < shades || 24 ≤ jobsDone w then some ["crew"] else if good.length ≤ bad.length then some ["shades"] else none
private def game (careless : Bool := false) (shades : Nat := 1) (watch : Bool := true) :=
  ({rules := rules_ careless shades watch,start := ship,limit := 240,over := over shades,sides := ["crew","shades"]} : Game _)

/-! ## The games -/

private def crewWins (g : Game σ) (n : Nat := 16) : Nat := (List.range n).countP fun k => g.wins "crew" (200+k)
-- Both teams win some games. A shade that strikes in front of others is found nearly always, and without witnesses the crew loses more often. These are limits for 16 fixed seeds and no rates.
#guard let n := crewWins game; 3 ≤ n && n ≤ 13
#guard 12 ≤ crewWins (game true) && crewWins (game false 1 false) ≤ 10
-- Without a shade the crew ends its work, and nobody falls.
#guard let r := (game false 0).play 200; r.won == some ["crew"] && jobsDone r.last == 24 && (crewOf r.last).length == people

private def tape := World.record (rules_ false 1 true) (ship 201) 900
private def saw (kind : String) : List (Float × Event) := tape.2.toList.filter fun (_,e) => e.kind == kind
-- In one whole game: only the shade strikes, each found body calls one vote, and words and ballots come from people who still stand.
#guard !(saw "downed").isEmpty && (saw "downed").all fun (_,e) => e.whom.any fun i => (tape.1.things[i]?).any (·.fact? "team" == some "shades")
#guard (saw "found").length == (saw "convened").length && (saw "voted").length == (saw "convened").length && (saw "told").all fun (_,e) => e.who != e.whom
#guard (saw "vote").all fun (t,e) => !(saw "downed").any fun (u,d) => d.who == e.who && u < t
-- The walls hold, and work happens only at the stations.
#guard tape.1.things.all fun t => t.kind != "person" || t.gone || t.at_.x.abs < 12 && t.at_.y.abs < 8 && 0 < t.at_.z
#guard !(saw "done").isEmpty && (saw "done").all fun (_,e) => (e.whom.bind (tape.1.things[·]?)).any (·.name == e.what)
-- The shade cannot do the work, and a worker at the same station can.
private def asShade : World :=
  let w := ship 1
  {w with things := (w.things.modify 1 fun t => {t with facts := [("team","shades")],frame := {at_ := ⟨-9,5,0.9⟩}}).modify 2 fun t => {t with facts := [("team","crew")],frame := {at_ := ⟨-10,
    4.8,0.9⟩}}}
private def work (i : Id) : Nat := (World.run ((Rule.of "one" fun w => if w.steps == 0 then #[.order {who := i,verb := "do",what := "wires",target := asShade.find? "wires"}] else #[]) ++
  tasks jobs) asShade 80
  |>.things.getD i default).count "job"
#guard work 1 == 0 && work 2 == 1
