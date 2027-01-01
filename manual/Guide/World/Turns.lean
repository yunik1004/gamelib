import VersoManual
import Gamelib.World
import Gamelib.World.Rules.Turns
import Gamelib.World.Rules.TurnsBoard
import Gamelib.World.Rules.TurnsCheck
import Gamelib.World.Rules.TurnsMind
import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.TurnsState

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add turns, skills and cards" =>
%%%
tag := "world-turns"
%%%

A turn fight is a thing in the world: a scene with seats. Who sits in it waits for the own turn, and the rest of the world can go on. Skills and cards are data. They work with a scene and without one. Put the blocks of this chapter into one file.

# Take turns
%%%
tag := "turns-scene"
%%%

{name Gamelib.World.Rules.Turns.scene}`scene` makes the thing with the seats, and {name Gamelib.World.Rules.Turns.turns}`turns` runs it. The mode `each` goes from seat to seat, `clock` lets fast ones act more often, `sides` gives whole sides a turn, and `together` keeps orders secret until all have chosen.

Import `Gamelib.World`, `Gamelib.World.Rules.Turns`, `Gamelib.World.Rules.TurnsBoard`, `Gamelib.World.Rules.TurnsCheck`, `Gamelib.World.Rules.TurnsMind`, `Gamelib.World.Rules.TurnsSkill`, `Gamelib.World.Rules.TurnsState`.

```lean
namespace Table
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Turns Gamelib.World.Rules.Turns.Text
open Blockout (Vec)

def floor : Thing where
  name := "floor"
  frame := {at_ := ⟨0,0,-0.5⟩}
  parts := #[{shape := .box ⟨50,50,1⟩}]
def person (name side : String) (x y : Float) (stats : List (String × Float) := []) : Thing where
  name
  side
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_ := ⟨x,y,1.1⟩}
  stats := ("walk",5) :: stats
  meters := [("health",⟨30,30,0⟩),("mana",⟨3,9,0⟩)]
def cut : Skill := {
  name := "cut", does := [.hit .target 10], target := some (.foe .user .it &&& .here .it), reach := 30}

def fight (mode : String) : World := {tick := 1/10, things := #[floor,
  person "ann" "red" 0 0 [("initiative",100)], person "bo" "blue" 3 0 [("initiative",150)],
  person "cy" "green" 0 3 [("initiative",80)], scene mode [1,2,3]]}
/-- Whoever may choose strikes the next seat. -/
def eager : Rule Unit := .of "eager" fun w => #[1,2,3].filterMap fun i =>
  if (w.thing? i).any (choosing w i) then
    some (.order {who := i, verb := "cut", target := some (i%3 + 1)}) else none
def order_ (mode : String) : List (Option Id) :=
  (((record (walk ++ turns ++ skills [cut] ++ eager) (fight mode) 24).2.toList.map (·.2)).filter
    (·.kind == "used")).map (·.who)
#guard (order_ "each").take 4 == [some 1,some 2,some 3,some 1]
#guard (order_ "clock").take 4 == [some 2,some 1,some 3,some 2]
```

# Write skills and states
%%%
tag := "turns-skills"
%%%

{name Gamelib.World.Rules.Turns.Skill}`Skill` holds costs, a target and a list of acts. {name Gamelib.World.Rules.Turns.State}`State` changes stats or acts at the end of a turn or each second. A resistance is a stat of the target, so the skill does not name it.

Continue in the same file.

```lean
def flame : Skill where
  name := "flame"
  does := [.hit .target 5 "fire", .give .target "burn" 2]
  target := some (.foe .user .it &&& .body .it)
  reach := 10
  sight := true
  costs := [.meter .user "mana" 2]
def burn : State := {name := "burn", on := "second", pulse := [.hit .target 1 "fire"]}

def health (w : World) (name : String) : Float :=
  (((w.find? name).bind w.thing?).map (·.level "health")).getD 0
def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t + 1e-6 && t + 1e-6 < w.time + w.tick).toArray.map
    fun (_,o) => .order o
def cast (t : Float) : Float × Order := (t,{who := 1, verb := "flame", target := some 2})
def magic (foe : Thing) := run (walk ++ skills [flame] ++ states [burn] ++ script [cast 0.1,cast 0.5])
  {things := #[floor, person "ann" "red" 0 0, foe], tick := 1/10} 40

-- The mana is enough for one flame. The fire burns for two more seconds.
#guard health (magic (person "bo" "blue" 5 0)) "bo" == 23
#guard health (magic (person "bo" "blue" 15 0)) "bo" == 30
#guard health (magic (person "bo" "blue" 5 0 [("take:fire",0),("resist:burn",0)])) "bo" == 30
```

# Play cards
%%%
tag := "turns-cards"
%%%

A card is a thing with an owner and a zone, such as `deck`, `hand` or `grave`. A skill with the field `card` comes from a card. {name Gamelib.World.Rules.Turns.deckFaults}`deckFaults` checks a deck against the limits of your game.

Continue in the same file.

```lean
def bolt : Skill where
  name := "bolt"
  card := some (.name .it "bolt" &&& .mine "hand")
  target := some (.foe .user .it &&& .here .it)
  does := [.hit .target 5]
  into := "grave"
  costs := [.meter .user "mana" 1]
def draw_ : Skill := {name := "draw", does := [.draw .user 2 (refill := some "grave")]}
def player (name side : String) : Thing := {
  name, side, meters := [("health",⟨20,20,0⟩),("mana",⟨3,9,0⟩)]}
def duel : World := {tick := 1/10, things := #[
  player "ann" "red", player "bo" "blue", scene "each" [0,1],
  card "bolt" 0 "hand", card "bolt" 0 "deck", card "shield" 0 "deck"]}
def played := run (turns ++ skills [bolt,draw_] ++ script [
  (0.3,{who := 0, verb := "bolt", target := some 1}),(0.9,{who := 1, verb := "pass"}),
  (1.3,{who := 0, verb := "draw"})]) duel 16
#guard health played "bo" == 15
#guard (pile played 0 "hand").size == 2 && (pile played 0 "grave").size == 1
-- Only the owner knows a hand, and nobody knows the deck.
#guard knows duel 0 3 && !knows duel 1 3 && !knows duel 0 4

def limits : List Limit := [
  {words := "cards", least := 3, most := 9}, {words := "copies of", each := true, most := 2}]
def deck (l : List String) : List Thing := l.map (card · 0 "deck")
#guard deckFaults limits (deck ["bolt","bolt","shield"]) == []
#guard (deckFaults limits (deck ["bolt","bolt","bolt"])).length == 1
```

# Move on cells
%%%
tag := "turns-board"
%%%

{name Gamelib.World.Rules.Turns.boards}`boards` puts squares or hexagons on any ground. The bodies walk to the cells, so walls and water still count. {name Gamelib.World.Rules.Turns.Cells.orders}`Cells.orders` lists the moves of a body.

Continue in the same file.

```lean
def board (grid : String) : Thing := {
  name := "board", stats := [("cell",1),("columns",9),("rows",9)], facts := [("grid",grid)]}
def reachable (grid : String) : Nat :=
  let w := World.ready {things := #[floor, board grid, person "ann" "red" 0 0 [("steps",2)]]}
  ((Cells.look? w 1).map fun cells => (cells.orders w 2).size).getD 0
#guard [reachable "square", reachable "diagonal"] == [12,24]
end Table
```
