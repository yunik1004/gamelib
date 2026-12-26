import VersoManual
import Gamelib.Interaction.Tracking
import Gamelib.Core.Deck.Groups
import Gamelib.Core.Deck.Mix
import Gamelib.Core.Deck.Reveal
import Gamelib.Core.Probability.Pool
import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Field
import Gamelib.Simulation.CardDuel.Text
import Gamelib.Simulation.Chatter
import Gamelib.Simulation.DayLife
import Gamelib.Simulation.DeckRun
import Gamelib.Simulation.Perk
import Gamelib.Simulation.Showdown
import Gamelib.Simulation.TileMatch
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Campaign
import Gamelib.Verification.Balance.Career
import Gamelib.Verification.Balance.Dial
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Luck
import Gamelib.Verification.Balance.Match
import Gamelib.Verification.Balance.Plans
import Gamelib.Verification.Balance.Players
import Gamelib.Verification.Balance.Stages

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Simulate a game and test its balance" =>
%%%
tag := "balance"
%%%

A simulation plays your rules many times with computer players. It compares versions of a design. It does not show
what people do or enjoy.

* Start with {ref "balance-lab"}[the balance of a whole game]. It names the steps that the other sections use.
* {ref "balance-players"}[Computer players for any game], {ref "balance-two-sides"}[records between two sides] and
  {ref "balance-audit"}[matchups, picks and luck] help with rules of your own.
* {ref "balance-dial"}[A choice of an amount] and {ref "balance-careers"}[growth over many runs] answer one question each.
* For a genre, see {ref "balance-deck-run"}[a run with a deck], {ref "balance-card-duel"}[a duel of two decks],
  {ref "balance-luck"}[a battle with known chances], {ref "balance-days"}[days and seasons],
  {ref "balance-levels"}[puzzle levels], {ref "maps-siege"}[tower defense], {ref "maps-tactics"}[a squad] or {ref "maps-workshop"}[a kitchen].

The {ref "brief-kind"}[table of kinds of games] links complete examples. For the limits of each engine, see
[game simulations](https://github.com/yunik1004/gamelib/blob/main/docs/Modules.md#game-simulations) in the module guide.

# Test the balance of a whole game
%%%
tag := "balance-lab"
%%%

Write the rules once as a function. Put all numbers in a structure. Then the design, the checks and the search use the same rules.

Import `Gamelib.Verification.Balance.Lab`.

```lean
namespace BalanceExamples.BalanceLab
open Gamelib Lab

structure Table where
  foe : Nat
  sword : Nat
  bow : Nat

/-- The player hits in 70 of 100 cases and has five turns. -/
def play (t : Table) (damage : Nat) (dice : Dice) : Bool := Id.run do
  let mut d := dice
  let mut left := t.foe
  for _ in [0:5] do
    let (hit,next) := d.chance 70
    d := next
    if hit then left := left - damage
  return left = 0

def table : Table := ⟨12,4,3⟩
def rate (t : Table) (damage : Nat) : Rat := (trial 500 (play t damage)).rate
def target : Band := ⟨75/100,90/100⟩

#guard target.judge (trial 500 (play table table.sword)).won 500 == .inside
#guard target.judge (trial 500 (play table table.bow)).won 500 == .below
-- Nobody needs the bow.
#guard dead [table.sword,table.bow] [()] (fun damage _ => rate table damage) == [(3,4)]

def foe : Knob Table := ⟨"foe",fun t => t.foe,fun t v => {t with foe := v.toNat},6,20⟩
#guard stress [foe] table (fun t => 0 < rate t t.sword) == []
#guard brittle [foe] table (fun t => rate t t.sword) (1/10) == ["foe"]
-- The player should feel changes of the foe, and of nothing else.
#guard misplaced [foe] table (fun t => rate t t.sword) (1/10) ["foe"] == ([],[])

/-- A stone sharpens the sword for all turns that are left. -/
def worth (stone turnsLeft : Nat) : Rat := stone*turnsLeft
#guard mistimed [1,2] [5,1] worth ⟨2,10⟩ == [(1,1)]
def good := rivals [[1,2],[2,3],[1,4]] (fun set => (set.sum : Rat)) 2
#guard good.length == 3 && shared good == []

/-- The saved result of the last review. -/
def marks : List Mark := [⟨"sword",rate table table.sword,1/50⟩]
#guard moved marks [("sword",rate table 4)] == []
#guard (moved marks [("sword",rate {table with foe := 13} 4)]).length == 1
end BalanceExamples.BalanceLab
```

1. State a target such as “a new player wins between 10 and 30 percent”. Use {name Gamelib.Lab.Band.judge}`Band.judge` to compare it with a sample. The answer `unsure` asks for more runs or a wider target.
2. Write several plans for the player. Include a plan that chooses by chance.
3. Use `dead` and `dominant` to find choices without a purpose. Use {name Gamelib.Lab.combos}`combos` to find sets that are worth much more than their parts.
   Use {name Gamelib.Lab.mistimed}`mistimed` to find items that help at one offer and not at another.
   Use {name Gamelib.Lab.rivals}`rivals` to list the sets that are nearly as good as the best one, and
   {name Gamelib.Lab.shared}`shared` to find an item that all of them need.
4. Use `stress` to try the ends of all ranges and `brittle` to find numbers that need care. Name the numbers that the player should feel, and
   use {name Gamelib.Lab.misplaced}`misplaced` to compare them with the result.
5. Use {name Gamelib.Lab.tune}`tune` to search for values. If each search stops at the same miss, change a rule instead of a number. Test the result with seeds that the search did not use.
6. Save the results as `Mark`s. After each change of a character, an item or a number, `moved` lists the results that changed. `Trial.flips` lists the runs that a change turned into a loss or a win.

Use {name Gamelib.Lab.trap}`trap` to find a plan that is worse than chance for a single hero. Use {name Gamelib.Lab.agree}`agree` and `drift` to compare predictions with records of real players. [A comparison with eight real fights](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/OpeningFights.lean) found most of the order and missed the exact values.

The simulation shows what your plans do. It does not show what people do or whether they enjoy it. [Lantern Descent](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/LanternDescent.lean) applies all steps to a run through eight floors.

# Review matchups, picks, growth and luck
%%%
tag := "balance-audit"
%%%

A win rate hides many problems. Ask for each of them. All limits below are choices for this example.

Import `Gamelib.Verification.Balance.Audit`.

```lean
namespace BalanceExamples.Audit
open Gamelib Lab

/-- Percent of won games for the row against the column. -/
def table : List (List Nat) := [[50,55,40],[45,50,58],[60,42,50]]
def rate (a b : Nat) : Rat := ((table.getD a []).getD b 0 : Nat)/100
#guard inconsistent [0,1,2] rate == []
#guard lopsided [0,1,2] rate ⟨45/100,55/100⟩ == [(0,2),(1,2),(2,0),(2,1)]
-- Each character has somebody who beats it.
#guard uncountered [0,1,2] rate (1/2) == []

/-- Won and played games of each build. -/
def builds : List Build := [⟨"axe",600,1200⟩,⟨"bow",50,200⟩,⟨"bell",70,100⟩]
def taste : Taste := { most := 7/10, rare := 1/10, rate := ⟨3/10,6/10⟩ }
#guard taste.check builds == [("axe",.crowded),("bow",.loved),("bell",.hidden)]

/-- The damage after each hour. The player gets nothing useful between the hours one and four. -/
def power : List Rat := [100,110,111,112,113,130]
#guard flats power (110/100) 3 == [(1,4)] && leaps power 2 == []

/-- Hours until the best armor. -/
def armor : List (String × Option Nat) := [("short sessions",some 30),("long sessions",some 5)]
#guard pace armor 4 40 5 == [.grind 30 5]

def streams : List Cashflow := [⟨"quests",.source,500⟩,⟨"shop",.sink,300⟩,⟨"market",.trade,900⟩]
#guard net streams == 200
end BalanceExamples.Audit
```

Use {name Gamelib.Lab.luck}`luck` on the results of many runs. It gives an unlucky, a usual and a lucky result. {name Gamelib.Lab.Taste.check}`Taste.check` needs the
picks of real players. {name Gamelib.Lab.net_trade}`net_trade` proves that trade between players does not remove money.

# Test a choice of an amount
%%%
tag := "balance-dial"
%%%

A player chooses the number of answers in a deck, the turns to wait or the level of a skill. If one end is always best, the player has no real choice.

Import `Gamelib.Verification.Balance.Dial`.

```lean
namespace BalanceExamples.Dial
open Gamelib Lab

/-- Wins of 1000 games with this number of answers in the deck. -/
def slow : Dial := .counted [(0,430,1000),(3,540,1000),(6,440,1000)]
def fast : Dial := .counted [(0,560,1000),(3,470,1000),(6,350,1000)]
#guard slow.verdict (1/100) == .inside 3
-- Against the fast deck, no answer at all is best.
#guard fast.verdict (1/100) == .least
#guard Dial.shift [slow,fast] (1/100) == .moves

-- More answers are always better, so the number is no real choice.
#guard (Dial.counted [(0,430,1000),(3,500,1000),(6,590,1000)]).verdict (1/100) == .most
-- Forty games do not decide.
#guard (Dial.counted [(0,18,40),(3,22,40),(6,17,40)]).verdict (1/100) == .unsure
-- Exact chances need no runs.
#guard (Dial.exact [(1,1/2),(2,1/2),(3,1/2)]).verdict 0 == .flat
end BalanceExamples.Dial
```

1. Measure at least three amounts: both ends and one amount between them. Change nothing else.
2. Read {name Gamelib.Lab.Dial.verdict}`Dial.verdict`. The first argument is the least difference that counts for a player. If the answer is `unsure`, play more games.
3. Measure the same amounts against each opponent and read {name Gamelib.Lab.Dial.shift}`Dial.shift`. The answer `moves` means that no amount is good enough everywhere.
4. Give the same check a design with a known fault. The check must find it on new seeds.

Use {name Gamelib.Lab.Dial.paired}`Dial.paired` if all amounts play the same seeds, because then common luck cancels. Noise can still give a false answer. The answer holds for the listed amounts and
for the players that made the results.

# Test a run with a deck of cards
%%%
tag := "balance-deck-run"
%%%

A run with a deck of cards joins a map, fights, rewards and shops. Write the cards, the enemies and the rules for the map as tables. The library plays them.

Import `Gamelib.Simulation.DeckRun`, `Gamelib.Verification.Balance.Stages`.

```lean
namespace BalanceExamples.DeckRun
open Gamelib Lab CardFight
open Gamelib.DeckRun (Room)

/-- Enemies announce the next move, so the player can choose between damage and block. -/
def rules : Rules := {
  cards := #[
    {name := "Cut",cost := 1,effects := [.hit 6]},
    {name := "Wall",cost := 1,effects := [.block 5]},
    {name := "Axe",cost := 2,effects := [.hit 15]},
    {name := "Lens",cost := 0,effects := [.draw 1]}]
  kinds := #[
    {name := "Rat",low := 14,high := 18,moves := #[
      {damage := 6,next := [1]},{block := 5,mine := {power := 1},next := [0]}]},
    {name := "King",low := 70,high := 70,moves := #[
      {damage := 13,next := [1]},{damage := 5,hits := 3,next := [0]}]}]}
#guard rules.issues == []

/-- Rules for a map. No route has two rests in a row. -/
def tower : Climb.Spec Room := {
  floors := 7,width := 3,paths := 3,top := .boss,base := .fight
  rooms := [(.fight,4),(.elite,2),(.rest,2)],fixed := [(0,.fight),(5,.rest)],apart := [.rest]}
def maps : List (Climb Room) := (List.range 30).map fun k => (tower.draw (.ofSeed k)).1
#guard maps.all fun m => m.issues == []
-- `often` bounds all routes of a map, not a sample of routes.
#guard maps.all fun m => (m.often (· == .rest)).any (1 ≤ ·.1)

def run : DeckRun := {
  rules,map := tower,health := 40
  deck := List.replicate 5 0 ++ List.replicate 4 1
  fights := [(0,[[0]]),(3,[[0,0]])],elites := [(0,[[0,0]])],bosses := [[1]]}
def player : DeckRun.Player := {cards := [(2,60),(1,30)],taste := [(.rest,10),(.elite,-10)]}
def results : List DeckRun.Result := plays 200 (run.run player fun _ => true)
#guard results.all fun r => !r.stalled
-- The boss is a wall in this draft. It ends more than half of the runs that reach it.
#guard spikes (hazard 7 (results.map (·.fell))) (1/2) == [6]

-- The lens pays for itself, so enough copies make a turn without an end.
#guard rules.loops == [[(3,1)]]
#guard (TurnPlay.bound? ⟨3,5⟩ (rules.turnPlays [] run.deck)).map (·.2) == some 3
end BalanceExamples.DeckRun
```

1. Check the tables with {name Gamelib.DeckRun.issues}`DeckRun.issues` first.
2. Bound the rooms of all routes with {name Gamelib.Climb.often}`Climb.often`. Use {name Gamelib.Climb.Spec.drawWith}`Spec.drawWith` to take only maps with fair routes.
   Compare players with different tastes on the same maps. Use `dominant` to find a way that is always best.
3. Give one more copy of a card to several decks and measure the change. Use {name Gamelib.Lab.idle}`idle` to find a card that no deck wants and
   {name Gamelib.Lab.staples}`staples` to find a card that all decks want.
4. Use {name Gamelib.CardFight.Rules.loops}`Rules.loops` to find cards that feed themselves. If the list is empty, {name Gamelib.TurnPlay.bound?}`TurnPlay.bound?` searches for a limit.
   {name Gamelib.TurnPlay.most_sound}`TurnPlay.most_sound` proves the limit for every order and every shuffle.
5. Use {name Gamelib.Lab.spikes}`spikes` for a floor that ends too many runs and {name Gamelib.Lab.within}`within` for the length of the fights.

The computer player searches one turn and rates cards with your list. It guesses the worth of a draw and of a lasting effect, so a card can be better than its result. [Hollow Bell](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/HollowBell.lean) applies all steps to a run through fifteen floors.

# Test a battle with known chances
%%%
tag := "balance-luck"
%%%

Dice and shuffled decks have exact chances. Calculate them first. Then use a simulation for the parts that depend on the players, and compare both where you can.

Import `Gamelib.Core.Probability.Pool`, `Gamelib.Core.Deck.Mix`, `Gamelib.Core.Deck.Reveal`, `Gamelib.Simulation.Showdown`, `Gamelib.Verification.Balance.Luck`.

```lean
namespace BalanceExamples.LuckBattle
open Gamelib Lab

/-- Two of six faces are a success. Each defense success removes one attack success. -/
def die : Distribution Nat := Pool.die 2 4
def blow : Distribution Nat := Pool.damage die 9 6
#guard 13/10 ≤ Pool.mean blow && Pool.mean blow ≤ 14/10
#guard Pool.atLeast blow 1 ≤ 2/3

/-- A card has points for an attack on one end and points for a move on the other end. -/
def deck : Deck.Mix.Groups (Nat × Nat) := [((3,1),6),((1,3),6),((2,2),8)]
def ends (c : Nat × Nat) : List (List Nat) := [[c.1,0],[0,c.2]]
-- One card pays with one end only. The skill needs four attack points and two points for a move.
#guard Deck.Mix.ready deck 2 ends [4,2] == 0
#guard 9/10 ≤ Deck.Mix.ready deck 4 ends [4,2]

/-- A deck of fifty cards. Eight cards cancel an attack. -/
def pile : Reveal.Pile := ⟨42,8⟩
#guard Reveal.through pile 1 == 84/100
-- Three attacks with three points each deal less than six of the nine points.
#guard (Reveal.sums ⟨pile,⟨0,0⟩⟩ [3,3,3]).mean (fun n => n) < 6

/-- Both players choose a side at the same time. The attacker wins two points on the left side. -/
def guess : Showdown Int Bool Bool := {
  rows := fun _ => [true,false],columns := fun _ => [true,false],score := fun s => s
  next := fun s a b => .certain (if a == b then s else if a then s+2 else s+1)}
def solved := guess.solve [0,1,2] 2 50 1
-- Equal limits prove that one round is worth two thirds of a point.
#guard (solved[(0 : Int)]?).any fun x => x.low == 2/3 && x.high == 2/3

-- A player who wins 60 of 100 games wins about 68 of 100 series up to three wins.
#guard series (3/5) 3 == 2133/3125
#guard luckShare (3/5) == 24/25

/-- A thousand attacks with one point. The check compares them with the exact chance. -/
def attacks (percent : Nat) : List Forecast :=
  (List.range 1000).map fun k => .event (84/100) ((Dice.ofSeed k).chance percent).1
#guard Forecast.fits (attacks 84)
#guard !Forecast.fits (attacks 75)
end BalanceExamples.LuckBattle
```

1. Use {name Gamelib.Pool.damage}`Pool.damage` for attack dice against defense dice. {name Gamelib.Pool.damage_total}`Pool.damage_total` proves that the chances have the sum one.
2. Use {name Gamelib.Deck.Mix.ready}`Deck.Mix.ready` for the chance that a hand can pay for a skill. It holds for a hand from the full deck.
3. Use {name Gamelib.Reveal.through}`Reveal.through` for one attack and {name Gamelib.Reveal.sums}`Reveal.sums` for several attacks in a row. The second one also covers a new deck.
4. List all states of a small hidden choice for {name Gamelib.Showdown.solve}`Showdown.solve`. Equal limits prove the worth of the game.
5. Store a {name Gamelib.Lab.Forecast}`Forecast` for each random result. {name Gamelib.Lab.Forecast.fits}`Forecast.fits` compares the sum of the results with the exact mean.
   Use separate seeds for each group of battles, and show that the check finds a planted fault.

{name Gamelib.Lab.luckShare}`luckShare` compares a win rate with an even chance. It measures the players that you supply. Computer players with simple rules do not predict real players.
[Glass Orchard](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/GlassOrchard.lean) and [Paper Comet](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/PaperComet.lean) apply all steps to complete battles.

# Compare the records of games between two sides
%%%
tag := "balance-two-sides"
%%%

Write your own game with your own record. An instance of `Lab.Match` tells the library who won, who began and who was in the lead. Then rates, seats and tables work without more code.

Import `Gamelib.Verification.Balance.Match`.

```lean
namespace BalanceExamples.TwoSides
open Gamelib Lab

/-- One game: the points of both sides. The first side has the first turn. -/
structure Game where
  mine : Nat
  theirs : Nat
  deriving Repr

instance : Lab.Match Game where
  won x := if x.mine = x.theirs then none else some (decide (x.theirs < x.mine))
  course x := ⟨[(x.mine : Int) - x.theirs],none⟩

/-- Each side rolls one die. The first turn gives one point, and `skill` adds points. -/
def play (one two : Nat) (dice : Dice) : Game :=
  let (a,dice) := dice.roll 6
  let (b,_) := dice.roll 6
  ⟨a+one+1,b+two⟩

/-- Three players with the skills zero, one and two. Each pair has its own seeds. -/
def games : Pairs Game := .of 3 2000 fun i j first => plays 2000 (play i j) first
#guard games.thin 2000 == []
-- The first turn helps, so look at both seats of two equal players.
#guard openers (plays 2000 (play 0 0)) > 55/100
def ab : List Game := plays 2000 (play 0 0)
def ba : List Game := plays 2000 (play 0 0) 100000
#guard (bothSeats ab ba - 1/2).abs ≤ 5/100
-- A game without a winner counts one half for each side.
#guard rate [(⟨3,3⟩ : Game),⟨4,3⟩] == 3/4
#guard Band.judgeWins ⟨45/100,55/100⟩ (opened ab) == .above
end BalanceExamples.TwoSides
```

1. Play many seeds with {name Gamelib.Lab.plays}`plays`. Two samples depend on each other if their ranges of seeds overlap.
2. Give an instance of {name Gamelib.Lab.Match}`Match` for the record.
3. Read {name Gamelib.Lab.rate}`rate` for the first side and {name Gamelib.Lab.openers}`openers` for the side with the first turn. Use {name Gamelib.Lab.bothSeats}`bothSeats` to compare two players.
4. Play everybody against everybody with {name Gamelib.Lab.Pairs.of}`Pairs.of`. Look for pairs with too few games with {name Gamelib.Lab.Pairs.thin}`Pairs.thin`, because a pair without a game has the rate one half.
5. Compare a rate with your target in {name Gamelib.Lab.Band.judgeWins}`Band.judgeWins`. It counts draws as half games.

{name Gamelib.Lab.winRate_swap}`winRate_swap` proves that the rates of both sides have the sum one.

# Let computer players test any game
%%%
tag := "balance-players"
%%%

Describe your game once: who acts, what a side sees, one step and the end. Then ready computer players can play it. Use them to find a simple idea that wins too often.

Import `Gamelib.Verification.Balance.Players`.

```lean
namespace BalanceExamples.Players
open Gamelib Lab

/-- Roll again or keep the points of the turn. A one loses the points of the turn. -/
structure Roll where
  first : Bool := true
  totals : Nat × Nat := (0,0)
  pot : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Roll.own (s : Roll) : Nat := if s.first then s.totals.1 else s.totals.2
def Roll.keep (s : Roll) : Roll :=
  let (a,b) := s.totals
  {first := !s.first,totals := if s.first then (a+s.pot,b) else (a,b+s.pot)}

/-- The move `true` rolls again. -/
def game : Lab.Game Roll Bool Roll where
  turn s := .of s.first
  view _ s := s
  step s x y dice :=
    let (n,dice) := dice.roll 6
    if !((if s.first then x else y).getD false) then (s.keep,dice)
    else if n = 0 then ({s with pot := 0}.keep,dice)
    else ({s with pot := s.pot+n+1},dice)
  over s :=
    if 60 ≤ s.totals.1 then some (.won true)
    else if 60 ≤ s.totals.2 then some (.won false) else none

def arena : Arena Roll Bool Roll := {game,start := fun d => ({},d),limit := 2000}

/-- Stop at `n` points, or with enough points to win. -/
def hold (n : Nat) : Player Roll Bool :=
  .rule s!"stop at {n}" fun s => some (decide (s.pot < n ∧ s.own + s.pot < 60))
def ideas : List (Player Roll Bool) := [hold 1,hold 60,.chance fun _ => #[true,false]]

-- No idea of this list beats a player who stops at 18 points.
#guard beaters (arena.ideas (hold 18) ideas 1000) == []
-- The same check finds that a stop after one roll is a bad plan.
#guard (beaters (arena.ideas (hold 1) [hold 18] 1000)).length == 1
-- A limit that is too short gives no rate. It does not count as a loss.
def short : Tally := .of ({arena with limit := 10}.versus (hold 18) (hold 1) 100)
#guard short.stopped == 100 && short.rate? == none
-- Mistakes cost games.
def shaky : Player Roll Bool := (hold 18).slips 50 fun _ => #[true,false]
#guard rate (arena.versus shaky (hold 18) 1000) < 1/2
end BalanceExamples.Players
```

1. Write a {name Gamelib.Lab.Game}`Game`. Give a side only the numbers that it can know in `view`. For a game in ticks, let both sides act in each step.
2. Make players with {name Gamelib.Lab.Player.rule}`Player.rule`, {name Gamelib.Lab.Player.chance}`Player.chance`, {name Gamelib.Lab.Player.greedy}`Player.greedy` or {name Gamelib.Lab.Player.weighted}`Player.weighted`.
3. Add mistakes with {name Gamelib.Lab.Player.slips}`Player.slips`, an unsteady aim with {name Gamelib.Lab.Player.blurs}`Player.blurs` and a reaction delay with {name Gamelib.Lab.Player.reacts}`Player.reacts`.
4. For a player that thinks about later steps, write a {name Gamelib.Lab.Model}`Model`. Its `imagine` fills the hidden parts and all dice by chance. Then use {name Gamelib.Lab.Model.ahead}`Model.ahead` for single moves or {name Gamelib.Lab.Model.plans}`Model.plans` for whole turns.
5. Play the simple ideas against your sensible player with {name Gamelib.Lab.Arena.ideas}`Arena.ideas`, and read {name Gamelib.Lab.beaters}`beaters`.

The game stops after `limit` steps. {name Gamelib.Lab.Tally}`Tally` counts such a game as stopped, and {name Gamelib.Lab.Tally.rate?}`Tally.rate?` gives no rate if there are too many of them. An empty answer of `beaters` covers the ideas in your list and the games that you played. Another idea can still win. The rates hold for these computer players and do not predict people.

A big game is faster in a module of your library than in a test file. In a test file, name the game and the players as definitions, so that each worker makes its own copy.

# Test a duel of two decks
%%%
tag := "balance-card-duel"
%%%

In a card duel, each player brings an own deck and hides the hand. Write the cards as data. The same rules serve players, computer players and checks.

Import `Gamelib.Core.Deck.Groups`, `Gamelib.Simulation.CardDuel.Audit`, `Gamelib.Simulation.CardDuel.Field`, `Gamelib.Simulation.CardDuel.Text`.

```lean
namespace BalanceExamples.CardDuel
open Gamelib Lab
open Gamelib.CardDuel

def blow (n : Nat) : Ability := {
  moment := .play,source := .hand,aim := .any,does := [.hurt n]}
def cards : Array Card := #[
  {name := "Squire",kind := .unit,cost := 1,attack := 1,health := 2},
  {name := "Guard",kind := .unit,cost := 2,attack := 2,health := 3
   traits := {guard := true}},
  {name := "Runner",kind := .unit,cost := 2,attack := 3,health := 1
   traits := {swift := true}},
  {name := "Spark",kind := .spell,cost := 1,abilities := [blow 2]},
  {name := "Giant",kind := .unit,cost := 5,attack := 5,health := 6}]
/-- The second player has one more card, and both players draw in each turn. -/
def rules : Rules := {
  cards,life := 15,hand := 3,second := 4,firstDraw := true}
#guard rules.issues == [] && rules.unclear == []

def deck (name : String) (l : List (Nat × Nat)) : Entry := {
  deck := {name,cards := l.flatMap fun x => List.replicate x.2 x.1}}
def fast : Entry := deck "fast" [(0,3),(2,3),(3,3),(1,3)]
def slow : Entry := deck "slow" [(0,3),(1,3),(3,3),(4,3)]
#guard [fast,slow].all fun e => e.deck.issues rules 12 == []

def duels : Table := table rules [fast,slow] 200
-- This finite sample compares two decks for these computer players only.
#guard duels.reports.length == 200 && duels.reports.all fun x => !x.endless
#guard duels.rate 0 1 + duels.rate 1 0 == 1
-- The proof of the flow model gives a limit for the moves of a turn.
#guard (rules.turnLimit? [0,1,2,3,4]).any fun n =>
  duels.reports.all fun x => x.longest ≤ n

/-- A spell that draws a card and pays for itself. -/
def spring : Card := {
  name := "Spring",kind := .spell,cost := 1
  abilities := [{moment := .play,source := .hand,does := [.draw 1,.mana 1]}]}
#guard ({rules with cards := cards.push spring} : Rules).loops [5] == ["Spring"]

-- The exact chance of a first hand of three cards without a Squire or a Runner.
#guard Deck.groupChance (Deck.groupSizes fast.deck.cards [fun c => c == 0 || c == 2])
  3 (fun c => c.getD 0 0 = 0) == 1/11
end BalanceExamples.CardDuel
```

1. Check the tables with {name Gamelib.CardDuel.Rules.issues}`Rules.issues`. Use {name Gamelib.CardDuel.Rules.unclear}`Rules.unclear` to find equal texts with different effects.
2. Look for turns without an end with {name Gamelib.CardDuel.Rules.loops}`Rules.loops`. {name Gamelib.TurnFlow.most_sound}`TurnFlow.most_sound` proves the limit of the flow model.
   No theorem says that the duel keeps this model, so compare the limit with simulated turns.
3. Play each deck against each other deck with {name Gamelib.CardDuel.table}`table`. Read {name Gamelib.Lab.openers}`openers` for the first player. Compare rules with
   and without an extra card for the second player.
4. Use {name Gamelib.Lab.cycles}`cycles` and {name Gamelib.Lab.shares}`shares` for the field, and {name Gamelib.CardDuel.drawnWorth}`drawnWorth` for single cards.
5. Search for a better list with {name Gamelib.CardDuel.improve}`improve`. Test a new card with {name Gamelib.CardDuel.slotIn}`slotIn`. Then give the same search a card that is
   much too strong, and count on how many seed sets it finds this card.
6. For answers in the turn of the other player, set `chain` in {name Gamelib.CardDuel.Rules}`Rules`. Then the last answer resolves first.

The computer players follow simple rules, so their rates compare versions of your design. They do not predict a field of real players, who find decks that the search does not.
[Tidewick Table](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/TidewickTable.lean) uses a purse that grows each turn.
[Court of Glass](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/CourtOfGlass.lean) uses a chain of answers.

# Test growth over many runs
%%%
tag := "balance-careers"
%%%

In some games a lost run buys permanent upgrades for the next one. Test the upgrades of a run and the growth between the runs.

Import `Gamelib.Simulation.Perk`, `Gamelib.Verification.Balance.Career`.

```lean
namespace BalanceExamples.Careers
open Gamelib Lab

/-- Upgrades of one run. They change the damage. A build has one hook. -/
def pool : List (Perk String String String Nat) := [
  { key := "salt hook", family := "salt", slot := some "hook", apply := fun tier n => n + 2 + tier },
  { key := "fire hook", family := "fire", slot := some "hook", apply := fun tier n => n + 3 + tier },
  { key := "ember", family := "fire", needs := [["fire hook"]], apply := fun _ n => 2*n }]
#guard Perk.issues pool == []
#guard Perk.legal pool [] ["fire hook","ember"] && !Perk.legal pool [] ["salt hook","ember"]
#guard Perk.build pool [("fire hook",1),("ember",0)] 4 == 16
-- The hooks share a slot, so nobody can meet both needs.
def steam : Perk String String String Nat :=
  { key := "steam", family := "both", needs := [["salt hook"],["fire hook"]], apply := fun _ n => n + 9 }
#guard Perk.issues (steam :: pool) == [.unreachable "steam"]

/-- Permanent upgrades. The second item needs the first one. -/
def shop : Career.Shop := { items := [⟨"health",[10,20,30],[]⟩,⟨"lamp",[25],[(0,1)]⟩] }
#guard shop.stuck == []

/-- Six rooms. Each level helps in each room. A room gives four coins. -/
def run (levels : List Nat) (_past : List Nat) (dice : Dice) : Nat × Nat := Id.run do
  let mut d := dice
  for room in [0:6] do
    let (hit,next) := d.chance (50 + 10*levels.sum)
    d := next
    if !hit then return (room,4*room)
  return (6,24)
def careers (runs : Nat) (shop : Career.Shop) : List (List (Career.Entry Nat)) :=
  sweep 200 fun seed => Career.play shop shop.cheapest run runs (.ofSeed seed)
def players := careers 30 shop

-- Few players win in the first run, and most of them win within 30 runs.
#guard Career.wonBy players (· == 6) 1 < 1/10 && 9/10 < Career.wonBy players (· == 6) 30
def progress (l : List (List (Career.Entry Nat))) : List Rat :=
  Career.blocks 5 (Career.curve l fun rooms => rooms)
#guard Career.walls (progress players) 3 (1/10) == []
-- With prices ten times as high, the players get no better.
def dear : Career.Shop := { items := [⟨"health",[100,200,300],[]⟩] }
#guard Career.walls (progress (careers 30 dear)) 3 (1/10) != []
end BalanceExamples.Careers
```

1. Clear the list of {name Gamelib.Perk.issues}`Perk.issues`. Each upgrade then has a legal order that leads to it.
2. Write a run as a function of the owned levels, the earlier results and the dice. Return the result and the income.
3. Use {name Gamelib.Career.wonBy}`Career.wonBy` to compare the wins by run number with your target.
4. Use {name Gamelib.Career.walls}`Career.walls` to find stretches without progress. Use
   {name Gamelib.Career.drought}`Career.drought` to find long times without a purchase.
5. Test a player who never learns as well as one who does. The earlier results let your function change the skill or the difficulty.

{name Gamelib.Lab.sweep}`Lab.sweep` shares the seeds between tasks. The rates hold for your rules and your plans, not for real players. [Bell Diver](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BellDiver.lean) applies the steps to an action game with eight rooms and 28 upgrades.

# Test a game with days, seasons and neighbors
%%%
tag := "balance-days"
%%%

A farm game, a village life game or a school game goes through days. Write the calendar once. Then use the same conditions for crops, shops, people and lines of talk.

Import `Gamelib.Simulation.Chatter`, `Gamelib.Simulation.DayLife`.

```lean
namespace BalanceExamples.DaysAndSeasons
open Gamelib

inductive Sky where | sun | rain deriving Repr, DecidableEq, Inhabited
def year : Almanac Sky where
  seasons := [⟨"spring",28,[(.sun,2),(.rain,1)]⟩,⟨"winter",28,[(.sun,1)]⟩]

/-- Peas grow in spring, need ten days and then give a harvest on each third day. Winter kills them. -/
def pea : Grower Sky where
  name := "pea"
  price := 40
  gives := [("peas",1)]
  days := 10
  again := some 3
  when_ := {seasons := [0]}
  dies := true
  helps := [.rain]
#guard pea.harvests year 0 56 == [10,13,16,19,22,25]
-- A shop can warn after the last day for a seed.
#guard pea.lastStart? year == some 17
#guard (pea.stay year (fun _ => 15) 0 56).profit == 50

/-- Pea soup needs peas and a day in the pot. -/
def ways : List (Almanac.Source String Sky) := pea.sources ++ [⟨"soup",{},["peas"],1,false⟩]
#guard year.earliest ways 0 3 "soup" == some 11
-- A player who misses it on day 18 waits for the next spring.
#guard year.longestWait? ways "soup" 0 56 == some 49
-- Nine days without rain in a row are rarer than one spring in five.
#guard year.runChance (· != .rain) 9 0 28 < 1/5

/-- Talk gives points on each day, and a gift counts once in a week. -/
def friend : Bond where
  high := 100
  fade := 1
  levels := [50,100]
  deeds := [⟨"talk",2,true⟩,⟨"gift",10,true⟩]
  limits := [⟨["talk"],1,1⟩,⟨["gift"],1,7⟩]
#guard friend.issues == []
#guard friend.pace (fun _ => ["talk","gift"]) == [some 15,some 29]
-- A short visit on each third day never reaches the first level.
#guard friend.stalls (fun d => if d % 3 == 0 then ["talk"] else []) 21

/-- The lines of one person. A line rests for one talk. -/
def talk : Chatter (String × Almanac.When Sky) Nat where
  lines := [("Good morning.",{}),("Mind the step.",{}),
    ("Peas are up!",{seasons := [0]}),("Snow again.",{seasons := [2]})]
  fits := fun l day => l.2.on year day none
-- The calendar has no third season, so nobody can hear the last line.
#guard talk.never (List.range 56) == [3]
#guard Chatter.silences (talk.run (List.range 56)) == []

/-- One day has 20 energy. The market buys on each day. -/
def life : DayLife Sky where
  calendar := year
  growers := [pea]
  energy := 20
  acts := [{name := "sell",uses := [("peas",1)],gains := [("coin",15)],minutes := 5}]
/-- The player buys no seeds after the day `stop`. -/
def wishes (stop : Nat) (s : DayLife.State Sky) : List DayLife.Do :=
  (List.range s.groups.length).flatMap (fun i => [.reap i,.tend i]) ++
    [.act "sell"] ++ if s.day ≤ stop then [.start "pea" 2] else []
def coins (stop : Nat) : Nat :=
  let days := life.live (life.wishing (wishes stop)) (life.begin_ [("coin",100)]) 28
  (days.getLast?.map (·.store.amount "coin")).getD 0
-- The last day for a seed matters: a player who ignores it wastes the coins of the season.
#guard coins 28 < 100 && 100 < coins 12
end BalanceExamples.DaysAndSeasons
```

Use {name Gamelib.Almanac.idleRules}`Almanac.idleRules` and {name Gamelib.Almanac.uncovered}`Almanac.uncovered` for lists of rules, such as the plan of a person for each kind of day. They find rules that never apply and days without a rule.
{name Gamelib.Almanac.earliest_least}`Almanac.earliest_least` proves that no chain of the given length gives a thing earlier. The model has no amounts, so a real player can be later.

{name Gamelib.DayLife.errands}`DayLife.errands` plays a player who walks between places. The player goes only where a step is possible. {name Gamelib.DayLife.follow}`DayLife.follow` plays a fixed list, such as the planned first day, and gives a reason for each refused step.
These players follow your rules and are no people. Compare designs with them on seeds that the tuning did not use. A result that depends on a few seeds is luck.

For a fishing game, {name Gamelib.Tracking.won}`Tracking.won` counts the catches of a player with a delay and an unsteady aim. {name Gamelib.Chatter.never}`Chatter.never` counts lines only. Read the lines aloud for their tone.

# Review puzzle levels and the way through them
%%%
tag := "balance-levels"
%%%

Three levels of a tile puzzle teach one new part each. The second level is hard, and the third one is a rest.
Play each level 200 times without a limit of moves. These games then give the rate for every limit.

Import `Gamelib.Simulation.TileMatch`, `Gamelib.Verification.Balance.Campaign`, `Gamelib.Verification.Balance.Levels`, `Gamelib.Verification.Balance.Plans`.

```lean
namespace BalanceExamples.Levels
open Gamelib Lab TileMatch

def meadow : Level :=
  { name := "Meadow", width := 6, height := 6, colors := 4, goals := [⟨.color 1,12⟩], moves := 8 }
def yard : Level :=
  { name := "Yard", width := 6, height := 6, crates := [(⟨0,4,1,2⟩,1),(⟨5,4,1,2⟩,1)],
    goals := [⟨.crate,4⟩], moves := 8 }
def bridge : Level :=
  { name := "Bridge", width := 6, height := 6, under := [(⟨1,2,4,2⟩,1)], goals := [⟨.under,8⟩],
    moves := 14 }
def levels : List Level := [meadow,yard,bridge]
#guard levels.all fun l => l.engine.issues == [] && l.engine.unreached == []
#guard crowdedDebuts (levels.map fun l => l.parts) == []

def usual : Player := ⟨"usual",85,0⟩
def games (l : Level) : List Game := l.engine.games usual 200 1000
def lefts (l : Level) : List (Array Nat) := (games l).map fun g => g.left
def aims : List Aimed :=
  [⟨"Meadow",⟨8/10,1⟩,false⟩,⟨"Yard",⟨3/10,7/10⟩,true⟩,⟨"Bridge",⟨7/10,1⟩,false⟩]
def scores : List Score := levels.map fun l => scoreIn l.moves (lefts l)
#guard offTarget aims scores == []
#guard restless aims (scores.map Score.rate) (1/10) == []
#guard rateIn 4 (lefts yard) + 1/10 < rateIn 8 (lefts yard)
#guard (yard.engine.winFrom? 5 6).isSome

def road : Campaign.Road :=
  Campaign.ofRecords (levels.map fun l => ((games l).map fun g =>
    { won := g.wins l.moves, seconds := 60, pay := 5 }).toArray).toArray
def rider : Campaign.Habit := { name := "one ride", visits := 1, seconds := 600 }
#guard 9/10 ≤ Campaign.finished (road.travels rider 7 200 1)
end BalanceExamples.Levels
```

1. Use {name Gamelib.TileMatch.Engine.issues}`Engine.issues` and
   {name Gamelib.TileMatch.Engine.unreached}`Engine.unreached` before you play a level.
2. Use {name Gamelib.Lab.crowdedDebuts}`Lab.crowdedDebuts` to find levels with too many new parts. In a game with enemies,
   {name Gamelib.Lab.unanswered}`Lab.unanswered` finds enemies that come before their answer.
3. Use {name Gamelib.Lab.offTarget}`Lab.offTarget` and {name Gamelib.Lab.restless}`Lab.restless` to compare the rates with your plan.
   Use {name Gamelib.Lab.rateIn}`Lab.rateIn` to try another limit without new games.
4. Use {name Gamelib.Campaign.Road.travels}`Road.travels` to follow players over days. Add lives, gates, prices and players who stop.

Only the first functions need the tile puzzle. The review and the way work for any game that gives wins and losses.
The player here follows a simple rule and is no person. The search {name Gamelib.TileMatch.Engine.winFrom?}`Engine.winFrom?` knows
the next tiles. If it finds nothing, a win can still exist. Use {name Gamelib.Lab.absence}`Lab.absence` to test the power of a search.
