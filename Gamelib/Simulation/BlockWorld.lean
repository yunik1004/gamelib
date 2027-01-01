import Gamelib.Simulation.BlockWorld.Check

/-!
# BlockWorld: a world of blocks to dig, build and survive in

Use this module for a game in which the player digs blocks, makes tools from them, builds, and lives through nights with creatures.
All blocks, goods, recipes, creatures, layers, fluids and rules come from the caller as lists with names.

1. Write a `BlockWorld`: `blocks`, `items`, `crafts`, `creatures`, the `land` and the `rules`. The goal is a list of blocks to place around the start (`builds`), goods to own (`owns`), or both.
2. Call `issues`. It lists unknown names, goods without a source or a use, ores that no tool opens, tools that never pay, goods for nothing and creatures that no lamp stops.
3. Call `Game.poor` for many seeds. It lists the seeds with too little for the goal. `Game.fair?` gives the next good seed.
4. Write some `Skill`s and lists of `Goal`s, and play whole games with `Game.games`. Each `Report` tells the time of each good, the defeats and their causes, and what the player dug and made.
5. Pass `audit := true`. Then `World.faults` compares the books of goods and blocks with the state, and the light with a new calculation, at the end of each day.
   `Game.play` can do so after each tick with `pace := 1`.
6. For a single rule, change a `World` with `World.change`, give orders with `World.tick`, and look at the result.

The parts:
* `Grid` holds the cells in flat arrays, and the light of the sky and of the lamps. A change of one block updates only the light near it.
* `Basic` holds the data, the compiled `Game` and the state.
* `Terrain` makes a world from a seed: hills, layers, caves, pools, ores and plants.
* `Tick` holds the orders and the order of events in a tick.
* `Route` finds ways that can dig, pillar and swim. `Pilot` holds the computer players.
* `Run` plays games and keeps reports. `Check` reads the data and the seeds.

## Limits of the model
* The world has a fixed size and one player. A body is one cell wide and two cells high, and it stands in the middle of a cell. A game with free movement needs a trial of its own for jumps and blows.
* Goods go straight into the bag, and nothing lies on the ground. A full bag loses the rest. There are no chests.
* A fluid runs forever from its source. Nobody drowns, and nobody carries a fluid.
* A block with a span looks only at its own level. New land can hold ceilings without support. They fall when somebody digs near them.
* `Game.shorts` counts goods and does not walk to them. `Game.loops` follows only recipes with one kind of input.
* The computer players know the recipes and the depths of the ores, but they see only what light and lines of sight show.
  They choose a tool, a weapon or a coat by what it would have saved up to now, see `World.worth`.
  They compare versions of a design and do not predict people.
* `World.faults` checks the states that it reads. It is no proof for all states. `Grid.put_count` and `Grid.shift_count` prove that one change of the grid adds and removes exactly one block, and
  that a falling block is neither lost nor doubled.
-/
