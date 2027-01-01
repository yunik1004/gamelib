import VersoManual
import Gamelib.World.Rules.ContestBall
import Gamelib.World.Rules.ContestCheck
import Gamelib.World.Rules.ContestGround
import Gamelib.World.Rules.ContestJudge
import Gamelib.World.Rules.ContestMind
import Gamelib.World.Rules.ContestSeason
import Gamelib.World.Rules.ContestTables
import Gamelib.World.Rules.ContestWatch
import Gamelib.World.Rules.Walk

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add contests and sports" =>
%%%
tag := "world-contests"
%%%

A sport is a few rules for balls and hands, and one {name Gamelib.World.Rules.Contest.Table}`Table` for the judge. The table says what happens when a ball enters a goal, a runner comes home or time is over.

* {name Gamelib.World.Rules.Contest.flight}`flight`, {name Gamelib.World.Rules.Contest.shots}`shots` and {name Gamelib.World.Rules.Contest.hands}`hands` move the ball.
* {name Gamelib.World.Rules.Contest.watch}`watch` reports what happens to it, and {name Gamelib.World.Rules.Contest.judge}`judge` decides.
* {name Gamelib.World.Rules.Contest.players}`players` read the same table, so they can play a sport that you invent.

A zone is an area, and its kind names its owner: `goal:red` belongs to the side `red`. Put all blocks into one file.

# Invent a contest
%%%
tag := "contest-table"
%%%

Each side guards a pit. A ball in a pit gives a point to all other sides, and two points win.

Import `Gamelib.World.Rules.ContestBall`, `Gamelib.World.Rules.ContestJudge`, `Gamelib.World.Rules.ContestMind`, `Gamelib.World.Rules.ContestSeason`, `Gamelib.World.Rules.ContestTables`, `Gamelib.World.Rules.ContestWatch`, `Gamelib.World.Rules.Walk`.

```lean
namespace Sports
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Contest
open Blockout (Vec)

def pits : Table where
  rows := [{on := "enter", what := "pit", then_ := [.give .foes "point",.stop "start" .owner]}]
  rungs := [{when_ := .race "point" 2, then_ := [.finish .lead]}]
  restarts := [{why := "start", place := .own "ring"}]
#guard pits.issues == []

def person (name side : String) (x y : Float) (mind : String := "") : Thing where
  name
  side
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_ := ⟨x,y,1.1⟩}
  stats := [("walk",6),("jump",5)]
  facts := [("mind",mind)]
def floor : Thing := {
  name := "floor", frame := {at_ := ⟨0,0,-0.5⟩}, parts := #[{shape := .box ⟨200,200,1⟩}]}
def ball : Thing where
  name := "ball"
  mass := 0.43
  frame := {at_ := ⟨0,0,0.11⟩}
  parts := #[{shape := .ball 0.11, bounce := 0.7}]
  stats := [("ball",1),("drag",0.25),("lift:spin",0.5),("roll",0.04)]
def zone (kind : String) (at_ size : Vec) : Area := {name := kind, kind, at_, size}
def air : Area := {name := "air", kind := "air", at_ := ⟨0,0,50⟩, size := ⟨200,200,120⟩, density := 1.2}

def kick : Tool := {verb := "kick", fast := 30, high := 1, best := 0.2}
def yard : World where
  things := #[floor, ball, person "ann" "red" (-0.7) 0, person "bo" "blue" 5 5]
  areas := #[air, zone "ring" {} ⟨1,1,1⟩, zone "pit:red" ⟨-9,0,0⟩ ⟨2,2,2⟩,
    zone "pit:blue" ⟨9,0,0⟩ ⟨2,2,2⟩]
/-- The kicks of Ann. The judge lets the ball rest at the start for a moment. -/
def kicks : Rule Unit := .of "kicks" fun w =>
  if w.steps % 20 == 0 then #[.order {who := 2, verb := "kick", aim := ⟨1,0,0⟩, amount := 0.5}] else #[]
def points (w : World) (side : String) : Nat :=
  (((w.find? side).bind w.thing?).map (·.count "point")).getD 0

def played := record (flight ++ shots [kick] ++ walk ++ watch ++ judge [pits] ++ kicks) yard 400
#guard 1 ≤ points played.1 "red" && points played.1 "blue" == 0
#guard played.2.any (·.2.kind == "point")
```

The score lies as goods with a thing that has the name of the side. So another rule can sell a point or steal one. {name Gamelib.World.Rules.Contest.Table.issues}`Table.issues` finds rows that lead nowhere.

# Count points, games and sets
%%%
tag := "contest-counts"
%%%

A {name Gamelib.World.Rules.Contest.Rung}`Rung` reads the goods of the sides. So points make games, and games make sets. {name Gamelib.World.Rules.Contest.When.race}`When.race` gives the number that a side needs and the lead that it needs.

Continue in the same file.

```lean
/-- Three points win a game, with a lead of two. -/
def gameRule : When := .race "point" 3 2
def leader (a b : Nat) : Option Nat := gameRule.lead? fun _ => [a,b]
#guard leader 3 2 == none
#guard leader 4 2 == some 0
#guard leader 1 3 == some 1

/-- Two games win the match, and each game starts at zero. -/
def sets : Table := {pits with rungs := [
  {when_ := gameRule, then_ := [.give .lead "game",.clear ["point"]]},
  {when_ := .race "game" 2, then_ := [.finish .lead]}]}
#guard sets.issues == []
```

# Let computer players play a known sport
%%%
tag := "contest-players"
%%%

`ContestTables` has ready tables, such as {name Gamelib.World.Rules.Contest.football}`football`, {name Gamelib.World.Rules.Contest.hoops}`hoops`, {name Gamelib.World.Rules.Contest.court}`court`, {name Gamelib.World.Rules.Contest.volley}`volley`, {name Gamelib.World.Rules.Contest.links}`links` and {name Gamelib.World.Rules.Contest.diamond}`diamond`. Change any field of them. A {name Gamelib.World.Rules.Contest.Coach}`Coach` joins the table with the tools, the tactics and the errors of a side.

Continue in the same file.

```lean
def strokes : List Tool := [
  {verb := "serve", held := true, slow := 5, fast := 25, high := 2.9, best := 2.4},
  {verb := "hit", slow := 2, fast := 22, reach := 1, high := 2.7, best := 1.5}]
/-- One short set to two points, with up to three touches for each side. -/
def set_ : Table := volley 2 1 3 2
def net : Thing where
  name := "net"
  kind := "net"
  frame := {at_ := ⟨0,0,1.8⟩}
  parts := #[{shape := .box ⟨0.05,9,1⟩}]
  stats := [("sheer",1)]
def beach : World where
  things := #[floor, ball, net, person "ann" "red" (-6) 2 "crew", person "ada" "red" (-2) (-1) "crew",
    person "bo" "blue" 6 2 "crew", person "ben" "blue" 2 (-1) "crew"]
  areas := #[air, zone "court:red" ⟨-4.5,0,0⟩ ⟨9,9,3⟩, zone "court:blue" ⟨4.5,0,0⟩ ⟨9,9,3⟩,
    zone "serve:red" ⟨-9.3,0,0⟩ ⟨1,1,1⟩, zone "serve:blue" ⟨9.3,0,0⟩ ⟨1,1,1⟩]
def coach : Coach := {table := set_, tools := strokes}
def evening := record (players "crew" coach ++ flight ++ shots strokes ++ watch ++ judge [set_] ++ walk)
  beach 3600

-- The set ends, and partners help each other.
#guard evening.2.any (·.2.kind == "over")
#guard evening.2.any (·.2.kind == "assist")
```

The name after `players` is the fact `mind` of the persons whom this coach leads. Give each side its own coach to compare two tactics. {name Gamelib.World.Rules.Contest.grid}`grid` plays each tactic against each other one, and {name Gamelib.World.Rules.Contest.unanswered}`unanswered` names a tactic that nobody beats. {name Gamelib.World.Rules.Contest.Coach.tricks}`Coach.tricks` gives players with one habit, such as a shot from everywhere. None of them may win clearly.

On a ship or a small planet, put the judge and the players inside {name Gamelib.World.Rules.Contest.upon}`upon`. Then the field moves with its ground.
The players know only what they see or hear from a partner. They do not predict people.

# Play a season
%%%
tag := "contest-season"
%%%

A {name Gamelib.World.Rules.Contest.League}`League` needs one function that plays a meeting. Use a run of a world, or {name Gamelib.World.Rules.Contest.quick}`quick` for a guess from the strengths.

Continue in the same file.

```lean
/-- Four clubs of different strength. Each pair meets two times. -/
def league : League Float := {play := fun l seed => (l,quick l 1.4 0.2 20 1 seed)}
#guard league.issues 4 == []

def season := league.season #[2,0,0,-2] 7
#guard season.rounds == 6 && season.log.length == 12
#guard season.champion == some 0
-- No club can be sure of the title before the first round.
#guard 0 < season.settled && season.settled ≤ 6
end Sports
```

A member can be any type, such as a squad with money and ages. `rest` changes it after a round, and `between` after a season. {name Gamelib.World.Rules.Contest.pairs_fair}`pairs_fair` proves for up to ten members that all pairs meet equally often.
