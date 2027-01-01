# gamelib

gamelib is a Lean 4 library for games. A game is one world and a list of rules. Fights, vehicles, goods, people, turns and contests are rules of the same kind, so any mix of them makes a game. Play the game with many seeds, check it for faults and prove properties of its rules.

## Installation

Use [Lean 4.36.0](lean-toolchain). Add the following dependency to your project's `lakefile.toml`.

```toml
[[require]]
name = "gamelib"
git = "https://github.com/yunik1004/gamelib.git"
rev = "main"
```

Run these commands from your project root.

```sh
lake update gamelib
lake build Gamelib
```

## Example

Two people stand on a floor and fight. Ann has more health. Save this example as `Check.lean`. Run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib Gamelib.World Gamelib.World.Rules

def person (name : String) (x health : Float) : Thing where
  name
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_ := ⟨x,0,1.1⟩}
  meters := [("health",⟨health,health,0⟩)]

def floor : Thing where
  name := "floor"
  frame := {at_ := ⟨0,0,-0.5⟩}
  parts := #[{shape := .box ⟨20,20,1⟩}]

def start : World := {things := #[floor, person "ann" 0 30, person "bo" 1 20]}

/-- Both people punch whenever they can. -/
def punches : Rule Unit := .of "punches" fun _ => #[
  .order {who := 1, verb := "punch", aim := ⟨1,0,0⟩},
  .order {who := 2, verb := "punch", aim := ⟨-1,0,0⟩}]

def rules := walk ++ strikes [{verb := "punch", amount := 5, reach := 1.5}] ++ mortal ++ punches
def last : World := run rules start 300

#guard (last.find? "bo").isNone
#guard (last.find? "ann").isSome
```

To add a ship, a shop or a card game, join its rule to the list. No other rule changes.

## Documentation

To make a game, read these in order.

1. [Build a game from rules](manual/Guide/World.lean), then the chapter of each subject that your game needs
2. [Check the game](manual/Guide/World/Checks.lean) for faults, bad choices and dead ends
3. [Write a brief](manual/Guide/Briefs.lean) that is complete enough for other people to build the game
4. [Read the limits of a check](docs/Modules.md#api-behavior-and-limits) before you trust its result

To find one part of the library:

- [Choose an API by task](manual/Guide/Tasks.lean) and follow its link to a checked example
- [Find a check for a design question](docs/Modules.md#find-a-check-for-a-design-question)
- [Look up a module and its imports](docs/Modules.md#module-index)
- [Build the manual and API reference](docs/Modules.md#build-the-documentation)
