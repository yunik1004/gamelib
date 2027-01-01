import VersoManual
import Gamelib.Simulation.Knockout
import Gamelib.Space.AreaMap.Hint
import Gamelib.Space.AreaMap.Roam
import Gamelib.Space.AreaMap.Vital

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Keys, hints and rounds" =>
%%%
tag := "maps"
%%%

An area map holds places, doors and facts without any meters. Search it for dead ends before you build the rooms. {ref "map-house"}[A house] gives its area map itself.

# Find a key that the player can lose
%%%
tag := "maps-clues"
%%%

A player can walk back through each door of this map. {name Gamelib.AreaMap.reaches?}`AreaMap.reaches?` tells whether the goal is possible, and {name Gamelib.AreaMap.alwaysReaches?}`AreaMap.alwaysReaches?` whether it stays possible after each choice. Both take free things at once, and a proof shows that they agree with the full search.

Import `Gamelib.Space.AreaMap.Roam`.

```lean
namespace MapExamples.Clues
open Gamelib AreaMap

/-- Thirty clues lie in two rooms. The ash is gone in the morning. A letter can replace it. -/
def search (letter : Bool) : AreaMap Nat String where
  places := [0,1]
  doors := both 0 1
  finds := (List.range 30).map (fun n => ⟨n % 2,s!"clue {n}",[],[]⟩) ++
    [⟨1,"ash",[],["morning"]⟩,⟨0,"morning",["clue 1"],[]⟩,⟨0,"proof",["ash","morning"],[]⟩] ++
    if letter then [⟨0,"proof",["morning","clue 2"],[]⟩] else []
def proof : Goal Nat String := {facts := [["proof"]]}

#guard (search false).reaches? 0 proof == some true
-- The player can sleep before the ash is found. Then the case is lost.
#guard (search false).alwaysReaches? 0 proof == some false
#guard (search true).alwaysReaches? 0 proof == some true
end MapExamples.Clues
```

The answer `none` means that the map does not fit these functions. Then use {name Gamelib.AreaMap.softlock}`AreaMap.softlock`, which visits each set of facts. Ten more things to collect make that search a thousand times longer.

# Give hints to a player who is stuck
%%%
tag := "maps-hints"
%%%

{name Gamelib.AreaMap.hint?}`AreaMap.hint?` names the next step. {name Gamelib.AreaMap.hint_sound}`AreaMap.hint_sound` proves that the step is open and that the goal stays in reach.

Import `Gamelib.Space.AreaMap.Hint`.

```lean
namespace MapExamples.Shed
open Gamelib AreaMap

def shed : AreaMap Nat String where
  places := [0,1]
  doors := both 0 1 ["key"]
  finds := [⟨0,"stone",[],[]⟩,⟨0,"key",[],[]⟩,⟨1,"seeds",[],[]⟩]
def seeds : Goal Nat String := {facts := [["seeds"]]}

-- The hint names the key and not the stone.
#guard (shed.hint? ⟨0,[]⟩ seeds).map (·.fact) == some (some "key")
#guard (shed.hint? ⟨0,["key"]⟩ seeds).map (·.path) == some [.go 1,.take "seeds"]
#guard shed.unguided 0 seeds == some []
#guard (shed.losing ["key"]).reaches? 0 seeds == some false
end MapExamples.Shed
```

# Check that lost health cannot trap the player
%%%
tag := "maps-vital"
%%%

Give the damage and the cure of each action. {name Gamelib.AreaMap.Vital.softlock}`Vital.softlock` searches
rooms, items and health together.

Import `Gamelib.Space.AreaMap.Vital`.

```lean
namespace MapExamples.Petals
open Gamelib AreaMap

def halls : AreaMap Nat String := {
  places := [0,1,2,3], doors := both 0 1 ++ both 1 2 ++ both 2 3 ["key"], finds := [⟨2,"key",[],[]⟩] }
def flower (vase : Nat) : Vital Nat String where
  most := 3
  cost _ a := if a = .go 2 then 1 else 0
  cure _ a := if a = .go 1 then vase else 0
def safe (v : Vital Nat String) : Bool :=
  match v.softlock halls 0 3 (fun s => s.1.place == 3) 30 with
  | .safe _ => true
  | _ => false

#guard safe (flower 3)
#guard !safe (flower 0)
end MapExamples.Petals
```

Room 2 hurts the player. Without the vase in room 1, repeated visits use all the health.

# Remove players after each round
%%%
tag := "maps-knockout"
%%%

State how many players advance from each field. Test every field size that the server allows.

Import `Gamelib.Simulation.Knockout`.

```lean
namespace MapExamples.Knockouts
open Gamelib Knockout

def rounds : List Round := [⟨"Race",fun n => (n+1)/2,.order⟩,⟨"Raft",fun n => (n+1)/2,.keep⟩,
  ⟨"Final",fun _ => 1,.order⟩]
#guard counts rounds 16 == [16,8,4,1]
#guard (List.range' 5 12).all fun n => issues rounds n == []
#guard issues rounds 2 == [.nobodyOut 1 1,.nobodyOut 2 1]

def falls := [("Ada",0),("Ben",12),("Cho",12),("Dee",30)]
#guard (cut .keep 2 falls).map Prod.fst == ["Ada","Ben","Cho"]
#guard (cut .drop 2 falls).map Prod.fst == ["Ada"]
end MapExamples.Knockouts
```

A lower number is a better result. {name Gamelib.Knockout.cut_fair}`Knockout.cut_fair` proves that nobody leaves
with a better result than a player who advances. Choose the rule for equal results in advance.
{name Gamelib.Knockout.Ties.keep}`keep` can exceed the planned number and {name Gamelib.Knockout.Ties.drop}`drop`
can remove everybody.
