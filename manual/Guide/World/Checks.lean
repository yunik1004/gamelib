import VersoManual
import Gamelib.World
import Gamelib.World.Check.Habits
import Gamelib.World.Check.Pace
import Gamelib.World.Check.Reach

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Check a game" =>
%%%
tag := "world-check"
%%%

{name Gamelib.World.Check.Game}`Check.Game` describes your rules, the start of each seed and the end. All checks read this one description, so they work for each mix of rules. Put the blocks of this chapter into one file.

The checks play computer players. Their results compare versions of a game. They do not predict people.

# Find words and things without use
%%%
tag := "check-faults"
%%%

{name Gamelib.World.Check.Game.look}`Game.look` plays some seeds, and {name Gamelib.World.Check.Game.faults}`Game.faults` lists the problems. A wrong word in an order is not an error of Lean, so this check is the first one to run.

Import `Gamelib.World`, `Gamelib.World.Check.Habits`, `Gamelib.World.Check.Pace`, `Gamelib.World.Check.Reach`.

```lean
namespace Check
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Check
open Gamelib.World.Rules.Fight (Attack)
open Blockout (Vec)

def person (name side : String) (x : Float) (health : Float := 30) : Thing where
  name
  side
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_ := ⟨x,0,1.1⟩}
  stats := [("walk",5)]
  meters := [("health",⟨health,health,0⟩)]
def floor : Thing where
  name := "floor"
  frame := {at_ := ⟨0,0,-0.5⟩}
  parts := #[{shape := .box ⟨40,40,1⟩}]
def punch : Attack := {verb := "punch", amount := 5, reach := 1.2}

/-- Walk to the other one and strike with `verb`. -/
def brute (who foe : Id) (verb : String) : Rule Unit := .of s!"brute {who}" fun w =>
  match w.thing? who, w.thing? foe with
  | some a, some b =>
    let way := b.at_ - a.at_
    #[.order {who, verb := if way.length < 1.5 then verb else "go", aim := way}]
  | _, _ => #[]
def standing (w : World) (side : String) : Float :=
  w.all.foldl (fun n (_,t) => if t.side == side then n + t.level "health" else n) 0
/-- The seed decides who has a little less health. -/
def duel (verb : String) (health : Float := 30) := ({
  rules := walk ++ strikes [punch] ++ mortal ++ brute 1 2 verb ++ brute 2 1 "punch"
  start seed := {things := #[floor, person "ann" "red" (-3) (if seed % 2 == 0 then health-5 else health),
    person "bo" "blue" 3 (if seed % 2 == 0 then 30 else 25)]}
  limit := 30
  sides := ["red","blue"]
  worth := standing
  over w :=
    let left := ["red","blue"].filter fun s => w.all.any fun (_,t) => t.side == s
    if left.length == 2 then none else some left} : Game _)
def keys (l : List Fault) : List String := l.map (·.key)

#guard keys ((duel "punch").faults ((duel "punch").look [1,2])) == []
-- The typing mistake is not in any rule.
#guard (keys ((duel "pumch").faults ((duel "pumch").look [1,2]))).contains "verb pumch"
```

# Compare choices
%%%
tag := "check-rates"
%%%

{name Gamelib.World.Check.Rates}`Rates` plays each choice in each case. It tells which choice is always the best and which one is never worth it. {name Gamelib.World.Check.Fair}`Fair` checks that equal sides win equally often.

Continue in the same file.

```lean
def rates : Rates := .of [("strong",(50 : Float)),("even",30),("weak",10)] [("duel",())] 20
  fun health _ seed => (duel "punch" health).wins "red" seed
#guard rates.best == ["strong"] && (rates.dead.map (·.1)).contains "weak"
def fair : Fair := {sides := ["red","blue"], margin := 1/5}
#guard fair.faults ((duel "punch").results 60) == []
#guard (keys (fair.faults ((duel "punch" 50).results 60))).contains "fair red"
```

# Check the pace
%%%
tag := "check-pace"
%%%

{name Gamelib.World.Check.Pace}`Pace` holds limits for the length, for quiet times and for crowds of events. A player feels these numbers, so measure them before a play test.

Continue in the same file.

```lean
def runs : Seen := (duel "punch").look [1,2]
def hits : Event → Bool := (·.kind == "hit")
#guard ({longest := 20, quiet := 5, counts := hits} : Pace).faults runs == []
#guard !(({longest := 1, counts := hits} : Pace).faults runs).isEmpty
```

# Find dead ends
%%%
tag := "check-reach"
%%%

{name Gamelib.World.Check.Search}`Search` tries all rows of your choices in a copy of the world. It finds a way to the goal, and it finds situations from which no way leads there. The result holds only for these choices and for the situations that the limit `most` allows.

Continue in the same file.

```lean
/-- A coin buys a key or a cake, and the door wants the key. -/
def hall (coins : Nat) := ({
  rules := trade ++ Rule.of "hall" fun w => w.orders.flatMap fun o =>
    let swap (a b : String) : Change := .deal [⟨some o.who,none,a,1⟩,⟨none,some o.who,b,1⟩]
    if o.verb == "buy" then #[swap "coin" o.what]
    else if o.verb == "open" then #[swap "key" "prize"] else #[]
  start := {things := #[{name := "ann", goods := [("coin",coins)]}]}
  choices := #[.once "buy the key" 0.1 #[{who := 0, verb := "buy", what := "key"}],
    .once "buy a cake" 0.1 #[{who := 0, verb := "buy", what := "cake"}],
    .once "open" 0.1 #[{who := 0, verb := "open"}]]
  key w := toString ((w.things.getD 0 default).goods)
  goal w := 0 < (w.things.getD 0 default).count "prize"
  most := 60} : Search _)
def found := (hall 1).explore
#guard ((hall 1).reach? found).map (hall 1).names == some ["buy the key","open"]
-- Who buys a cake with the only coin cannot win any more.
#guard (found.faults (hall 1)).length == 1
-- The search proves that its way reaches the goal.
example {way : List Nat} (h : (hall 1).reach? found = some way) :
    (hall 1).goal ((hall 1).replay way).1 = true := (hall 1).reach?_sound h
end Check
```

{name Gamelib.World.Check.Habit}`Habit` finds cards or attacks that nobody takes, {name Gamelib.World.Check.Chains}`Chains` finds rows without an end, and {name Gamelib.World.Check.Seats}`Seats` finds players who wait too long. {ref "briefs"}[A brief] joins all these checks.
