import Gamelib.Simulation.Colony.Check

/-! Management games with people: a survival colony, a town with households, a park with guests, a village with porters or a sealed station. The player builds a place, and people with needs live and work there.

Write a `Colony` with goods, needs, kinds of buildings, people, events and goals. `Colony.game` makes the numbers, and `Game.sample` plays many seeds with a `Player`.
* `Colony.issues` finds mistakes in the data, and `burden` compares the labor for one person with the time of this person.
* `Report` tells who died and why, what each kind of building waited for, where the time went, and which shortage caused the next one. `spirals` finds shortages that feed themselves.
* `Colony.without` removes a part, so the same seeds show its worth. `Game.repair` tells how long a mistake can be repaired. `Report.calmAt` tells when the last danger was.
* `plan`, `steward`, `chancer` and `idler` are players, and `Skill` makes each of them slow and forgetful.

The engine is deterministic and uses whole numbers. The player sees the `World` and never the dice.

Limits:
* A building fills one site. There is no form of a building, no wall and no room. The way between two places is a number from `Colony.far`, and people do not block each other on it. A game with roads must compute this number itself.
* People go through stores without a queue. All stores share one stock, and porters go to the nearest store. The goods of a price and of a trade come from this stock at once.
* A group has one level for each need, one health and one home. An illness belongs to the whole group.
* An illness spreads between all people and not only between neighbors. A raid is a number against a shield and no fight on a map. Use `Siege`, `BoardBattle` or `Sectors.Fight` for the fight.
* People have no friends, families or memories. `cheers` holds only the change of the mood by an event or a death.
* A cause of a shortage is the most frequent reason in the counters of its period. It is a good hint and no proof. A shorter `period` gives a finer answer.
* The steward and the plans are simple rules. Their rates compare versions of a design and do not predict people. -/
