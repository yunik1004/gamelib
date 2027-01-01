import Gamelib.Simulation.OnlineWorld.Check

/-! A persistent online world: thousands of players over months, and battles for groups of 5 to 40 players. The two parts meet in one table. `Raid.odds` plays a battle with many gear levels and
players, and `OnlineWorld` reads
the chance of each group from this table.

**The battle.** Write a `Raid` with classes and enemies, and a `Fight` with a ground and seats for the roles.
* `Raid.play` plays one battle with a computer player in each seat. `Habits` tell how late, how often and how well a player reacts.
* An enemy attacks the player with the greatest threat. Its moves warn first: circles on the ground, a slice, a circle that players share, one that they carry away, a hit on all, a blow on one, and
calls for help.
* `Raid.swaps`, `Raid.lacking` and `Raid.worth` ask who carries the battle, whether it needs each role, and what a class is worth.

**The world.** Write an `OnlineWorld` with goods, works, battles, trades and kinds of players. `OnlineWorld.play` plays all days.
* Each price comes from the offers and the bids of players in a `Book`. Fees, shops, tries and wishes take coins out of the world, and `State.balanced` shows that no coin comes from nowhere.
* `State.index` and `State.purse` show inflation, `State.collapsed` a good that nobody wants, `State.wages` the best way to earn, `State.queue` the waiting time of each role, and `State.finish` how
long the battles last.
* A battle with `levels` is open for players who still learn. `State.first` tells how long they play before their first group, and `State.line` how long each role waits in one week.
* A kind with `program` is an automated farmer. Play the world with and without it and compare `State.payOf`.

The engine is deterministic. The same seed gives the same battle and the same world.

Limits:
* The bodies of a battle do not push each other, and players see all warnings through walls. Players walk straight, so a ground with many walls needs another pilot.
* A pulse on a player and an enemy counts for itself. Other conditions with the same name replace each other, also from two players.
* In the world, a player is a rule with noise and no person. Nobody has friends, a guild, a plan for next week or a wish to cheat with prices. A group forms from the queue and never plays together
again.
* A group wins by the mean of its gear and skill. The table knows nothing about a group with one strong and one weak member. Its battles have classes in turn.
* The gear of a player is one number for each slot. Goods have no quality and do not spoil. A trade takes no time, and the whole world has one market.
* The usual price moves half of the way to the mean price of the day, and by three percent more if offers or bids are left. Another market can swing more or less.
* A player waits in a queue while it works. A player without a group loses the minutes of the battle.
* A player signs up only at the start of a visit. A level in the middle of a visit opens a battle on the next one, so `State.first` gives an upper limit.
* With `lend`, a player who takes a missing role wins as often as before, and the share who say yes is the same for all kinds. Test the battle itself with players who do not know their role.
* `dues` counts the purse, and with `duesOnBids` the own bids. Nobody in the trial hides coins, and nobody has a second person.
* A guide in an early battle plays longer on this evening and loses no work.
* A signup for a battle counts even if the visit ends before the battle does.
-/
