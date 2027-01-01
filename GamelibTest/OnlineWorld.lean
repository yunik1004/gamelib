import Gamelib.Simulation.OnlineWorld

/-! Small cases for `Gamelib.OnlineWorld`: an order book, single ticks of a battle, group battles with known winners, the audits, and a world with a few players. -/

namespace GamelibTest.OnlineWorld
open Gamelib Gamelib.OnlineWorld

/-! ## The order book -/

/-- Two offers with one price and a dearer one. -/
def book : Book := ((({} : Book).offer 1 10 5 3).offer 2 12 5 3).offer 3 10 5 3
-- The cheaper offer goes first, and then the older one. The buyer pays the price of the offer.
#guard (book.buy 12 12).2 == #[⟨1,10,5⟩,⟨3,10,5⟩,⟨2,12,2⟩]
#guard (book.buy 11 12).2 == #[⟨1,10,5⟩,⟨3,10,5⟩]
#guard (book.buy 9 12).2 == #[]
#guard let b := (book.buy 12 12).1; (b.stock,b.units,b.coins,b.bestOffer) == (3,12,124,some 12)
-- The best bid comes first. A seller with a higher limit gets nothing.
def wanted : Book := (({} : Book).bid 1 7 2 1).bid 2 9 2 2
#guard (wanted.sell 7 3).2 == #[⟨2,9,2⟩,⟨1,7,1⟩] && (wanted.sell 10 3).2 == #[] && wanted.escrow == 32
-- An order stays until its last day ends.
#guard let (b,offers,bids) := wanted.close 1; (b.bestBid,b.wanted,offers.size,bids.map (·.owner)) == (some 9,2,0,#[1])
#guard (({} : Book).offer 1 5 0 1) == {}

/-! ## A battle -/

def guardian : Class := {name := "Guard", role := .defend, health := 2000, armor := 50, reach := 250, skills := #[
  {name := "Shout", taunts := true, rest := 30, hold := 0, reach := 1500}, {name := "Shove", harm := 40, threat := 400}]}
def healer : Class := {name := "Healer", role := .heal, health := 1000, pool := 100, gain := 10, reach := 1000, skills := #[
  {name := "Rise", aim := .fallen, cast := 5, rest := 100, reach := 1500, raises := 40},
  {name := "Mend", aim := .friend, heal := 300, cost := 10, cast := 5, reach := 1500, below := 90}, {name := "Poke", harm := 10, reach := 1200}]}
def archer : Class := {name := "Archer", role := .harm, health := 1000, reach := 1200, skills := #[
  {name := "Shut up", stops := true, rest := 60, hold := 0, reach := 1500}, {name := "Arrow", harm := 100, reach := 1500}]}
def ogre : FoeKind := {name := "Ogre", health := 16000, hit := 700, moves := #[
  {name := "Stomp", shape := .around, first := 30, every := 60, warn := 12, harm := 900, radius := 500},
  {name := "Scream", shape := .all, first := 50, every := 80, warn := 12, harm := 700, stops := true}]}
def raid : Raid := {classes := #[guardian,healer,archer], kinds := #[ogre], power := fun g => g, body := fun g => g}
def fight : Fight := {name := "Ogre", foes := ["Ogre"], ground := {arena := some ⟨(-1500,-1500),(1500,1500)⟩}, start := (-800,0), lair := (0,0), seats := (1,1,3), limit := 600, raises := 1}
def good : Habits := {name := "good", react := 3, misses := 2, idles := 2, knows := 95}
def bad : Habits := {name := "bad", react := 9, misses := 60, idles := 50, knows := 10}

def start : Battle := raid.begin_ fight (raid.team fight 100 good) (.ofSeed 1)
/-- The battle after one act of one player. -/
def once (i : Nat) (a : Act) (b : Battle := start) : Battle := b.act raid fight i a
-- Armor halves the harm. A fall clears the threat and tells the cause.
#guard ((start.hurt raid 0 500 "test").heroes[0]!).health == 1750
#guard let b := (start.strike raid 2 0 50 100).hurt raid 2 1000 "test"; b.falls == #[⟨2,0,"test"⟩] && (b.foes[0]!).threat == .replicate 5 0
-- A skill out of reach does nothing. A step goes 120 centimeters.
#guard once 0 {use := some (1,0)} == start
#guard let b := once 2 {go := some (500,0)}; FlatGround.Point.far (b.heroes[2]!).at_ (start.heroes[2]!).at_ ≤ 120 && b != start
-- Healing counts only for missing health, and half of it is threat.
#guard let b : Battle := {start with foes := start.foes.map fun e => {e with target := some 0}}
  ((b.mend raid 1 0 300 100).heroes[1]!).healed == 0 && (((b.hurt raid 0 200 "test").mend raid 1 0 300 100).foes[0]!).threat[1]! == 50
-- A taunt gives the most threat.
#guard let b := once 0 {use := some (0,0)} (start.strike raid 2 0 1000 100); (b.foes[0]!).target == some 0 && (b.foes[0]!).threat[0]! == 1151
-- A cast ends with a step.
#guard let b := once 1 {use := some (1,0)}; (b.heroes[1]!).casting.isSome && ((once 1 {go := some (0,0)} b).heroes[1]!).casting.isNone
-- Only as many friends stand up as the battle allows.
#guard let b : Battle := {start with heroes := start.heroes.modify 2 fun h => {h with health := 0}}
  b.allows 1 healer.skills[0]! 2 && !({b with raises := 0} : Battle).allows 1 healer.skills[0]! 2
-- Shared harm divides, and full harm does not.
def zone (shape : Shape) : Zone := {no := 0, foe := 0, move := 0, shape, at_ := (0,0), radius := 300, width := 900, start := 0, ends := 10}
#guard (zone .mark).hits none (300,0) && !(zone .mark).hits none (301,0) && (zone .front).hits none (200,195) && !(zone .front).hits none (200,205) && !(zone .front).hits none (-200,0)

def rate (r : Raid) (h : Habits) : Rat := r.rate fight (r.team fight 100 h) 24
#guard rate raid good ≥ 90 && rate raid bad ≤ 10
-- Without a healer or a defender the group loses.
#guard raid.lacking fight 100 good .heal 24 = 0 && raid.lacking fight 100 good .defend 24 = 0
-- The same seed gives the same battle.
#guard raid.play fight (raid.team fight 100 good) (.ofSeed 5) == raid.play fight (raid.team fight 100 good) (.ofSeed 5)
#guard (raid.swaps fight (raid.team fight 100 bad) good 4).length == 5
#guard raid.issues [fight] 4 == []
#guard raid.issues [{fight with foes := ["Troll"], raises := 0}] 4 == [.unknown "Troll"]
#guard ({raid with classes := #[guardian,healer]} : Raid).issues [fight] 4 == [.noRole .harm,.unstoppable "Ogre" "Scream"]
#guard raid.issues [fight] 9 == [.trap "Ogre" "Stomp"]

/-! ## Chances -/

def odds : Odds := {gears := #[100,120], cells := #[#[0,50],#[40,100]]}
#guard (odds.at_ 100 0,odds.at_ 110 0,odds.at_ 120 50,odds.at_ 200 900,odds.at_ 50 100) == (0,20,70,100,50)

/-! ## A small world -/

def world : OnlineWorld := {
  goods := #[{name := "ore", vendor := 2, guess := 10}, {name := "blade", guess := 120, vendor := 30, worth := 20, wears := some 110}, {name := "potion", guess := 40, vendor := 5, worth := 25}],
  works := #[{name := "hunt", minutes := 10, coin := 30, xp := 100}, {name := "mine", minutes := 10, trade := some "miner", gives := [("ore",4)], xp := 100, room := some 400},
    {name := "forge", minutes := 10, trade := some "smith", takes := [("ore",6)], gives := [("blade",1)], xp := 50, simple := false},
    {name := "brew", minutes := 10, trade := some "smith", takes := [("ore",2)], gives := [("potion",1)], xp := 50, simple := false}],
  contents := #[{name := "Ogre", seats := (1,1,3), odds := {gears := #[100,120], cells := #[#[40,90],#[90,100]]}, minutes := 30, weekly := 3, uses := [("potion",1)], dry := 5, coin := 20, fee := 5
                 loot := 120, chance := 30, marks := 4}],
  trades := [("miner",2),("smith",1)],
  kinds := #[{name := "regular", count := 120, minutes := .replicate 7 90, spread := 60}, {name := "newcomer", count := 30, minutes := .replicate 7 90, spread := 60, joins := (14,14)},
    {name := "program", count := 6, minutes := .replicate 7 1000, program := true, raids := 0}],
  cap := 5, need := fun _ => 400, coin := 50, cut := 5, wishes := #[("house",2000)], days := 42}
#guard world.issues == []
-- Each fault has its name.
#guard ({world with goods := world.goods.pop} : OnlineWorld).issues.any (· matches .unknown "brew" "potion")
#guard ({world with works := world.works.push {name := "swap", minutes := 1, takes := [("blade",1)], gives := [("ore",100)]}
                    goods := world.goods.modify 1 fun g => {g with shop := some 100}} : OnlineWorld).issues.contains (.loop "swap")
#guard ({world with contents := world.contents.map fun c => {c with gear := 200}} : OnlineWorld).issues.contains (.closed "Ogre")

def played : State := world.play 3
#guard played.balanced && played.days.size == 42 && played.weeks.size == 6
#guard played.days.any (·.volumes.any (0 < ·)) && 50 ≤ played.cleared 0
-- A newcomer needs time, and both kinds find groups.
#guard played.gearOf world "newcomer" 1 == 0 && played.gearOf world "newcomer" 2 < played.gearOf world "regular" 2
#guard Role.all.all fun r => (played.queue 0 r).1 ≤ 240
-- Without a thing to buy, the coins grow faster.
#guard played.purse.getLastD 0 < ({world with wishes := #[]}.play 3).purse.getLastD 0
#guard played.days == (world.play 3).days && played.days != (world.play 4).days

/-! ## A battle for people who still learn -/

/-- The small world with a battle from level 2 on, and with or without coins for guides. -/
def school (guide : Nat) : OnlineWorld := {world with contents := world.contents.push {name := "Ogre's child", seats := (1,1,3), odds := {gears := #[100], cells := #[#[80,95]]}, minutes := 20
                                                                                       weekly := 5, loot := 0, chance := 0
                                                                                       levels := some (2,3), flat := some 100, xp := 100, lasting := some ("a boat",2), guide}}
#guard (school 200).issues == []
def taught : State := (school 200).play 3
def alone : State := (school 0).play 3
#guard taught.balanced && alone.balanced && taught.lines.size == 6
-- The early battle comes long before the first one of the highest level.
#guard 2*(taught.first (school 200) "regular").1 ≤ (played.first world "regular").1
-- The table of the battle counts, and not the gear of the people.
#guard 80 ≤ taught.cleared 1
-- The weeks of a queue add up to all of it.
#guard ((List.range 6).map fun k => (taught.line 1 .harm k).2.2).sum = (taught.waits[5]!).found
-- With guides, the few newcomers get the thing of the battle and wait less.
#guard 80 ≤ taught.holds (school 200) "newcomer" 1 && alone.holds (school 0) "newcomer" 1 ≤ taught.holds (school 200) "newcomer" 1

/-! ## The question about a missing role -/

/-- The school with few defenders and no second role, so many people wait for one. -/
def narrow (lend : Option (Nat × Nat)) : OnlineWorld :=
  {school 200 with lend, kinds := world.kinds.map fun k => {k with roles := (4,30,66), second := 0}}
/-- The people who learn and found a group for the early battle. -/
def served (s : State) : Nat := ((List.range 3).map fun r => (s.waits[3+r]!).found).sum
def asked : State := (narrow (some (15,50))).play 3
def unasked : State := (narrow none).play 3
#guard asked.balanced && unasked.balanced
-- Fewer people who do harm go home without a group, and more people learn.
#guard 2*(asked.queue 1 .harm).2 < (unasked.queue 1 .harm).2 && served unasked < served asked
-- If all say no, or if nobody waits so long, only the finder looks more often.
#guard ((narrow (some (15,0))).play 3).days == ((narrow (some (5000,50))).play 3).days && ((narrow (some (15,0))).play 3).days != asked.days

/-! ## Dues on the coins in bids -/

/-- A world with dues on each coin. -/
def taxed (duesOnBids : Bool) : State := ({world with dues := some (0,100), duesOnBids, days := 8} : OnlineWorld).play 3
#guard (taxed true).balanced && (taxed false).sinks[7]! < (taxed true).sinks[7]!

end GamelibTest.OnlineWorld
