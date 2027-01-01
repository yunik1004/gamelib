import Gamelib.Simulation.OnlineWorld.Book
import Gamelib.Simulation.OnlineWorld.Pilot
import Gamelib.Simulation.Supply

/-! The rules of an online world with a population, and the state that the simulation changes from day to day. `OnlineWorld.Day` plays one day.

Prices are whole coins, times are minutes, and shares are percents. A `Bill` names goods with amounts. -/

namespace Gamelib
open OnlineWorld
open Supply (Bill)

namespace OnlineWorld

/-- A good that players make, find, trade and use up. -/
structure Good where
  name : String
  /-- What the game pays for one unit. These coins are new. -/
  vendor : Nat := 0
  /-- What the game asks for one unit. These coins disappear. Without a number, only players sell the good. -/
  shop : Option Nat := none
  /-- The price that people expect before the first trade. -/
  guess : Nat := 10
  /-- The minutes of play that one unit is worth to somebody who uses it. -/
  worth : Nat := 0
  /-- The good is a piece of gear of this level for any slot. -/
  wears : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- A way to earn alone: a hunt, a daily task, gathering or a craft. The numbers count for one round. -/
structure Work where
  name : String
  minutes : Nat
  /-- Only a player with this level or trade can do it. -/
  level : Nat := 0
  trade : Option String := none
  takes : Bill := []
  gives : Bill := []
  /-- New coins, and coins that disappear. -/
  coin : Nat := 0
  fee : Nat := 0
  xp : Nat := 0
  /-- The rounds of one day that the ground can feed. If all players together do more, each later round gives less. -/
  room : Option Nat := none
  /-- The rounds of one player in one day. -/
  most : Option Nat := none
  /-- A program can do it without a person. -/
  simple : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A battle for a group, as a part of the week of a player. -/
structure Content where
  name : String
  seats : Nat × Nat × Nat
  odds : Odds
  /-- The minutes of an evening with this battle, and how often the group can try in it. -/
  minutes : Nat
  tries : Nat := 1
  /-- Each lost try counts like so many more gear levels for the next one, because the group learns. -/
  eases : Nat := 0
  gear : Nat := 0
  /-- The wins of one player in a week. -/
  weekly : Nat := 7
  /-- The days of the week on which the battle is open. The world starts on day zero. A large group forms sooner if all players come on the same days. -/
  open_ : List Nat := [0,1,2,3,4,5,6]
  /-- What each player uses up in an evening. Somebody who has nothing plays as with `dry` gear levels less. -/
  uses : Bill := []
  dry : Nat := 0
  /-- New coins for a win, and coins that disappear for each try. -/
  coin : Nat := 0
  fee : Nat := 0
  /-- Each player of a group that wins finds a piece of this level in `chance` of 100 cases. A piece that is no better becomes `scraps`. -/
  loot : Nat
  chance : Nat
  scraps : Bill := []
  /-- Each win also gives a mark. So many marks buy a piece for the worst slot. Zero means no such shop. -/
  marks : Nat := 0
  /-- The game splits the queue into so many parts by the skill of the players. -/
  brackets : Nat := 1
  /-- A battle for players who still learn. It opens at the first of these levels, and up to the second one it gives points for each win. Without a pair, a battle opens only at the highest level. -/
  levels : Option (Nat × Nat) := none
  /-- Everybody fights with this gear, whatever they wear. `odds` holds the chances for this level of the world. -/
  flat : Option Nat := none
  /-- The points toward the next level for a win. -/
  xp : Nat := 0
  /-- A thing that a player gets once, for so many wins, and that no later battle makes useless. Such a battle needs no better `loot` to be worth a visit. -/
  lasting : Option (String × Nat) := none
  /-- New coins for a guide: a player above these levels who has the lasting thing. A guide does other work until a group calls, and fills a seat only if somebody in the group still learns. The
  coins come for a win with somebody who
  does not have the thing yet. -/
  guide : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A kind of player. -/
structure Kind where
  name : String
  count : Nat
  /-- The usual minutes of play for each day of the week. -/
  minutes : Array Nat
  /-- The usual minute of the day at which a player comes, and how far it moves. -/
  login : Nat := 1140
  spread : Nat := 180
  /-- The skill lies between these numbers. It has 100 points from one player of `Odds` to the next one. -/
  skill : Nat × Nat := (0,200)
  /-- The weights of the roles, and the percent of players who also play a second role. -/
  roles : Nat × Nat × Nat := (20,20,60)
  second : Nat := 0
  /-- Percent of the time for groups. -/
  raids : Nat := 50
  /-- Percent by which this kind likes a work more or less than its pay. A work without an entry has 100. -/
  likes : List (String × Nat) := []
  /-- How far a player misjudges the pay of a work, in percent. -/
  blur : Nat := 40
  /-- The first day of a player lies between these days. -/
  joins : Nat × Nat := (0,0)
  /-- After so many days without a new piece, level or wish, a player leaves in one of ten cases each day. -/
  patience : Nat := 60
  /-- The players of 10000 who leave each day for reasons outside of the game. -/
  leaves : Nat := 0
  /-- A program that farms. It does only `simple` works and joins no group. -/
  program : Bool := false
  /-- It buys cheap goods and sells them again. -/
  flips : Bool := false
  /-- The players of 1000 who buy the coins of a program on one day, against the rules. -/
  cheats : Nat := 0
  deriving Repr, DecidableEq, Inhabited

end OnlineWorld

/-- A world. Everything here is a decision of the designer. -/
structure OnlineWorld where
  goods : Array Good
  works : Array Work
  contents : Array Content
  /-- The trades with their weights. Each player has one of them for ever. -/
  trades : List (String × Nat)
  kinds : Array Kind
  slots : Nat := 6
  /-- The gear level of a new player. -/
  gear : Nat := 100
  /-- The highest level, and the points from each level to the next one. -/
  cap : Nat := 20
  need : Nat → Nat
  /-- Percent of the points for a player of this level on this day of the world. -/
  helps : Nat → Nat → Nat := fun _ _ => 100
  coin : Nat := 0
  /-- What every player asks at least for 100 minutes, and the part of the purse that 100 minutes are worth to a rich player: with 50, a player with 5000 coins gives 100. -/
  wage : Nat := 1
  thrift : Nat := 50
  /-- Percent of a sale that disappears, and thousandths of the price of an offer that disappear at once. -/
  cut : Nat := 5
  post : Nat := 0
  /-- The days that an order waits. -/
  lasts : Nat := 2
  /-- The level from which a player can use the market. -/
  market : Nat := 1
  /-- After so many minutes of work in one day, each work gives only this percent. -/
  tires : Option (Nat × Nat) := none
  /-- Things that a player buys once from the game, in this order. The coins disappear. -/
  wishes : Array (String × Nat) := #[]
  /-- On the first day of each week, a player pays so many thousandths of the coins above a free amount: `(free,thousandths)`. -/
  dues : Option (Nat × Nat) := none
  /-- The dues also count the coins that lie in the own bids. The payment still comes out of the purse. -/
  duesOnBids : Bool := false
  /-- The question about a missing role in a battle with `levels`: `(minutes,percent)`. As soon as somebody who learns has waited for so many minutes, the finder asks the other players in the
  queues of this battle, guides first, to take a role without enough players. So many of 100 players say yes, always the
  same ones. Only a role that has players to spare gives one away. With the question, the finder looks at these queues in each quarter of an hour, and not only after a sign-up. -/
  lend : Option (Nat × Nat) := none
  /-- Programs of 1000 that the game finds on one day. It takes all that they have, and they start again. -/
  finds : Nat := 0
  days : Nat := 168
  deriving Inhabited

namespace OnlineWorld

/-! ## The state -/

structure Person where
  kind : Nat
  role : Role
  second : Option Role := none
  trade : Nat := 0
  skill : Nat := 0
  born : Nat
  level : Nat := 0
  xp : Nat := 0
  slots : Array Nat
  coin : Nat := 0
  bag : Array Nat
  /-- The wins of this week and the marks for each battle. -/
  locks : Array Nat
  marks : Array Nat
  /-- The usual income of 100 minutes, in coins. -/
  pay : Nat := 0
  wishes : Nat := 0
  /-- The last day with a new piece, level or wish. -/
  gain : Nat
  gone : Option Nat := none
  /-- The first day with the highest level, and the first day on which no battle has a better piece. -/
  grown : Option Nat := none
  /-- The minutes of play, and the minute in which the first group started. -/
  played : Nat := 0
  met : Option Nat := none
  done : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- The sum of the levels in all slots. -/
def Person.gear (p : @& Person) : Nat := p.slots.foldl (·+·) 0
/-- The number and the level of the worst slot. -/
def Person.worst (p : @& Person) : Nat × Nat := p.slots.size.fold (init := (0,p.slots.getD 0 0)) fun i _ m => if p.slots[i]! < m.2 then (i,p.slots[i]!) else m

/-- The numbers of the whole world at the end of a day. -/
structure Snap where
  heads : Nat := 0
  /-- The coins of all players and of their bids. -/
  coins : Nat := 0
  prices : Array Nat := #[]
  volumes : Array Nat := #[]
  minted : Nat := 0
  burned : Nat := 0
  deriving Repr, DecidableEq, Inhabited
/-- The sums of one kind of player in one week: players at the end of the week, their gear, levels and coins, and the value and the minutes of all their works. -/
structure Week where
  heads : Nat := 0
  gear : Nat := 0
  level : Nat := 0
  coins : Nat := 0
  earned : Nat := 0
  worked : Nat := 0
  deriving Repr, DecidableEq, Inhabited
/-- The queue of one role for one battle. -/
structure Wait where
  /-- Players who got a group, the minutes that they waited, and players without a group on that day. -/
  found : Nat := 0
  minutes : Nat := 0
  missed : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The world at one moment, with the records of all days before. -/
structure State where
  people : Array Person
  books : Array Book
  /-- The price that people expect. It follows the trades. -/
  prices : Array Nat
  /-- The units of each good that players trade on a usual day. A sensible worker does not make what nobody buys. -/
  flow : Array Nat
  /-- The rounds of each work today, and the percent that a round gave yesterday. -/
  rounds : Array Nat
  yields : Array Nat
  minted : Nat := 0
  burned : Nat := 0
  /-- New coins from each work, then from battles, then from the vendor, then from the start of players. -/
  sources : Array Nat
  /-- Lost coins: fees of works, the shop, the cut and the fees of the market, tries of battles, wishes, coins of programs that the game found, coins of players who left, weekly dues. -/
  sinks : Array Nat
  /-- Minutes and value of each work, over all days. -/
  minutes : Array Nat
  value : Array Nat
  /-- Groups and wins of each battle, and the queue of each battle and role. -/
  groups : Array (Nat × Nat)
  /-- The players who fought without the goods of the battle. -/
  dry : Array Nat
  waits : Array Wait
  /-- `waits` at the end of each week. -/
  lines : Array (Array Wait) := #[]
  days : Array Snap := #[]
  /-- For each week, one entry for each kind. -/
  weeks : Array (Array Week) := #[]
  week : Array Week
  dice : Lab.Dice
  deriving Repr, Inhabited

def sinkNames : List String := ["fees of works","shop","market","tries","wishes","found programs","players who left","dues"]
end OnlineWorld
end Gamelib
