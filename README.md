# gamelib

gamelib is a Lean 4 library for modeling game rules, checking input traces and proving properties of game states.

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

A window includes its first tick and excludes its end tick. Save this example as `Check.lean`. Run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib

def inputWindow : Window := ⟨0, 10, by decide⟩

#guard inputWindow.active 0
#guard !inputWindow.active 10
```

## Documentation

To design a game, read these in order.

1. [Write a brief for a new game](manual/Guide/Briefs.lean): the steps, a small brief to copy and an example for each kind of game
2. [Find a check for a design question](docs/Modules.md#find-a-check-for-a-design-question)
3. [Choose an API by task](manual/Guide/Tasks.lean) and follow its link to a checked example
4. [Read the limits of a check](docs/Modules.md#api-behavior-and-limits) before you trust its result

For the library itself:

- [Look up a module and its imports](docs/Modules.md#module-index)
- [Build the manual and API reference](docs/Modules.md#build-the-documentation)
