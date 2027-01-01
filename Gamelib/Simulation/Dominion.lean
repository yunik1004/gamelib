import Gamelib.Simulation.Dominion.Audit

/-!
# Dominion: turn-based strategy with towns, research, treaties, wars and ruling houses

Use this module for a game in which some powers share a map of hexagons, found towns, study technologies, make treaties, fight and hand the rule from parent to child. All kinds, numbers and names
come from the caller.

1. Write the `Rules`: terrains, finds, buildings, technologies, troops, traits, and the numbers for towns, war, the ruling house and treaties. All kinds name each other by strings.
2. Write a `Shape` for the maps, a list of `Goal`s and a score. A `Dominion` holds all of them.
3. Call `issues`. It lists unknown names, technologies that nobody can reach, and kinds without a use.
4. Write some `Plan`s and `Skill`s, or your own `Lab.Player`s that read a `View`.
5. Play many games with `tales`, and read them with the functions of `Tale`: wins of plans and seats, goals that end games, early leaders, wars without a result, powers that wait, and the
decisions in a turn.

`game d bars` can take things away from one seat. Compare the wins with and without a thing to find out what it is worth.

The parts:
* `Dominion.Basic` holds the data, the state and the orders.
* `Dominion.Land` makes maps from a seed. The starts of a map are worth about the same.
* `Dominion.Rules` holds sight, ways, supply, fights, wars, towns, successions and research.
* `Dominion.Play` holds the orders, the turn, the end of a game and the view of a player.
* `Dominion.Minds` holds the computer players.
* `Dominion.Audit` holds the checks.

## Limits

* The powers take their turns one after another, and never at the same time.
* One troop stands on a cell. There are no stacks, no generals, no experience and no ships: a troop crosses water if its power knows the technology for this ground.
* Supply counts only in a war. A river gives food and defense, and it slows a troop down. It carries no trade.
* A trade gives both sides the same fixed goods. There are no routes, no prices and no loans.
* A town works cells by itself. The player chooses the focus and the line. There are no specialists and no religion.
* Heirs have an age and traits. They do not die before the ruler, they do not plot, and they have no parents on record.
* A war between more than two powers is a set of wars between two powers. Each pair makes its own peace.
* The view hides troops, coin, heirs and research of others. Numbers tell nothing more: a town has the number of its place on the map,
  and troops of others get new numbers in each view.
* `Plan` thinks about the present turn only. The rates of its games compare versions of a design. They do not predict people.
* A map compares the cells near the starts. It does not compare the room for later towns. Measure the wins of each seat.
-/
