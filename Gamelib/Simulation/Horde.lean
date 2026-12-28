import Gamelib.Simulation.Horde.Check
import Gamelib.Simulation.Horde.Dodge

/-! A few heroes against many enemies and many shots, seen from above, one tick at a time in whole numbers.

A designer writes statuses, shots, weapons, powers, enemies, pickups, upgrades, gear and stages as data. `Horde.Rules` holds the parts that need a function, such as the damage of two elements that work together, and `twist` can change the
whole world after each tick. So one engine plays a survival run with weapons that fire by themselves, a scrolling shooter with patterns and bombs, a dungeon of rooms with a dash, a hunt for gear, and each of them with
several heroes.

* `Horde.issues` finds mistakes in the data.
* `Horde.play` plays one game with computer players, and its `Report` tells the damage of each weapon, the health that each enemy took, the upgrades in their order and the course. `Horde.sample` plays many seeds.
* `Horde.gifts`, `Horde.without` and `Horde.withPick` measure what an upgrade is worth.
* `Horde.Pattern.dodge` asks whether a hero can pass a pattern of shots at all.

Limits: the ground is flat, and bodies are disks. Without `Stage.paths`, a body only slides along a wall. With it, enemies on the ground and computer players find ways around walls that are wider than the body by one square. A shot tests its hits once in a tick along its way against the present places of the bodies, so
two fast bodies can pass each other. Hits at the same tick follow the grid and not the distance. An enemy attacks only while it is on the screen of its nearest hero, and `hand`, `cost`, `stock` and `acts` of its weapons do nothing. All heroes act at the same time without delay. Offers stop the time. A computer player follows no script of a pattern and learns nothing, so
its win rate belongs to it and not to people. -/
