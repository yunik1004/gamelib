import VersoManual
import Gamelib.Simulation.Perk
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Career
import Gamelib.Verification.Balance.Dial
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.Match
import Gamelib.Verification.Balance.Players
import Gamelib.Verification.Balance.Stored
import Gamelib.Verification.Balance.Strong
import Gamelib.World.Basic

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Simulate a game and test its balance" =>
%%%
tag := "balance"
%%%

A simulation plays your rules many times with computer players. It compares versions of a design. It does not show what people do or enjoy.

For a {name}`Gamelib.World`, use {ref "world-check"}[the checks of a game] first. This chapter helps with rules that have a state of their own.

* Start with {ref "balance-lab"}[the balance of a whole game]. It names the steps that the other sections use.
* {ref "balance-players"}[Computer players for any game], {ref "balance-strong"}[strong players], {ref "balance-two-sides"}[records between two sides] and {ref "balance-audit"}[matchups, picks and luck] help with rules of your own.
* {ref "balance-dial"}[A choice of an amount] and {ref "balance-careers"}[growth over many runs] answer one question each.

# Keep luck out of a claim about wins
%%%
tag := "balance-clear"
%%%

A trial with fixed seeds always gives the same result. This makes the build stable, but it does not make the claim true. With 48 games, a side that really wins half of its games often wins 60 of 100. Ask for a clear verdict.

Import `Gamelib.Verification.Balance.Stored`.

```lean
namespace BalanceExamples.Clear
open Gamelib Lab

-- "The new guard wins more than half." 29 of 48 look good and prove nothing.
#guard (29 : Rat)/48 > 1/2 && !(Wins.above ⟨29,48⟩ (1/2))
#guard Wins.above ⟨1160,1920⟩ (1/2)
-- How many games does a clear verdict need, if the share stays the same?
#guard Wins.needs ⟨29,48⟩ ⟨0,1/2⟩ == some 154

/-- A long trial. The setup holds the rules. -/
def play (damage seed : Nat) : Bool := ((Dice.ofSeed seed).roll 100).1 < 50+damage
def rows : List (Stored Nat) :=
  [{name := "strong hit",setup := 9,first := 5000,games := 2000,won := 1178,head := 1982525727247}]
/-- The mark that `mark` gave at the time of the trial. -/
def mark : String := toString (repr (StoredTrials.setups rows))
def trials : StoredTrials Nat := {rows,mark := "[(\"strong hit\", 9, 5000, 2000)]"}
#guard trials.issues mark play == []
#guard trials.holds ["strong hit"] fun l => l.all (·.between (1/2) (2/3))
-- Another rule makes the stored result old.
#guard trials.issues mark (fun damage seed => play (damage+30) seed) != []
end BalanceExamples.Clear
```

1. Choose the number of games before the trial, and use seeds that no tuning used. A trial that grows until it passes lets luck through.
2. Judge a share with {name Gamelib.Lab.Wins}`Wins`, a difference with {name Gamelib.Lab.Gap}`Gap`, and a number such as deaths or coins with {name Gamelib.Lab.Mean}`Mean`. State the greatest possible distance of two numbers as the `range` of a mean, because a small sample can miss the rare great ones. Each asks for 2.5 standard deviations to spare. Use {name Gamelib.Lab.Gap.paired}`Gap.paired` if both versions play the same seeds.
3. Read `issue?`. It says how many games are missing. If the share lies on the limit, more games do not help. Change the design, or find a better reason for the limit.
4. If the trial is too long for the build, play it once in a compiled program, and keep the counts in {name Gamelib.Lab.StoredTrials}`StoredTrials`. The mark tells when the rules changed, and the build plays the first games again and compares each answer with `head`. {name Gamelib.Lab.StoredTrials.measure}`StoredTrials.measure` prints both numbers.
5. Give the sample a broken version that really plays a broken game. Such a game fails clearly after few matches.

The smallest of ten shares is often low by chance, so demand a clear verdict for each of them. The verdict holds for these computer players. It does not say how people play.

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

1. State a target such as “a new player wins between 10 and 30 percent”. Use {name Gamelib.Lab.Band.judge}`Band.judge` to compare it with a sample. The answer `unsure` asks for more runs or a wider target. If you need only yes or no, let {name Gamelib.Lab.Band.holds}`Band.holds` play until the answer is clear.
2. Write several plans for the player. Include a plan that chooses by chance.
3. Use `dead` and `dominant` to find choices without a purpose. Use {name Gamelib.Lab.combos}`combos` to find sets that are worth much more than their parts.
   Use {name Gamelib.Lab.mistimed}`mistimed` to find items that help at one offer and not at another.
   Use {name Gamelib.Lab.rivals}`rivals` to list the sets that are nearly as good as the best one, and
   {name Gamelib.Lab.shared}`shared` to find an item that all of them need.
4. Use `stress` to try the ends of all ranges and `brittle` to find numbers that need care. Name the numbers that the player should feel, and
   use {name Gamelib.Lab.misplaced}`misplaced` to compare them with the result.
5. Use {name Gamelib.Lab.tune}`tune` to search for values. If each search stops at the same miss, change a rule instead of a number. Test the result with seeds that the search did not use.
6. Save the results as `Mark`s. After each change of a character, an item or a number, `moved` lists the results that changed. `Trial.flips` lists the runs that a change turned into a loss or a win.

Use {name Gamelib.Lab.trap}`trap` to find a plan that is worse than chance for a single hero. Use {name Gamelib.Lab.agree}`agree` and `drift` to compare predictions with records of real players.

The simulation shows what your plans do. It does not show what people do or whether they enjoy it.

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
   For short games with large rules, {name Gamelib.Lab.playsWith}`playsWith` gives each worker its own copy.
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

# Check whether the balance holds for strong players
%%%
tag := "balance-strong"
%%%

A fair result between weak players can be wrong. People get better, and then one side can win nearly always. Give the same player more time to think, step by step, and watch the result.

Import `Gamelib.Verification.Balance.Strong`.

```lean
namespace BalanceExamples.Strong
open Gamelib Lab

/-- Take one, two or three stones. The last stone wins.
The state holds the stones and whether the first seat moves. -/
def moves (v : Nat × Bool) : Array Nat := (Array.range (min 3 v.1)).map (· + 1)
def game : Lab.Game (Nat × Bool) Nat (Nat × Bool) where
  turn s := .of s.2
  view _ s := s
  step s x y d := ((s.1 - ((if s.2 then x else y).getD 1),!s.2),d)
  over s := if s.1 = 0 then some (.won !s.2) else none
def arena : Arena (Nat × Bool) Nat (Nat × Bool) :=
  {game,start := fun d => ((10,true),d),limit := 20}

def thinker : Thinker ((Nat × Bool) × Dice) Nat (Nat × Bool) where
  game := game.party
  who v := if v.2 then 0 else 1
  moves
  imagine v d := (v,d)
  key v := v.1.toUInt64
def player (tries : Nat) : Player (Nat × Bool) Nat := thinker.player {tries}

def points (o : Option Bool) : Option Int := o.map fun won => if won then 1000 else -1000
/-- Both sides have the same budget. Does the first seat win? -/
def question (budget seed : Nat) : Option Int :=
  points (arena.play (player budget) (player budget) (.ofSeed seed)).won
/-- The greater budget against the smaller one. The seats change with the seed. -/
def duel (now before seed : Nat) : Option Int :=
  points (arena.seat (player now) (player before) (seed/2) (seed%2 = 1)).won
def ladder : List Rung := climb (doubles 2 9) duel question 60

-- Weak players see a fair game. Strong ones show that the first seat always wins.
#guard ladder[0]!.result.share < 6/10 && ladder[8]!.result.share == 1
-- The result stops moving at some budget, but not among the first four.
def settles : Settled → Bool
  | .from_ _ => true
  | _ => false
#guard settles (verdict ladder (1/10)) && !settles (verdict (ladder.take 4) (1/10))
end BalanceExamples.Strong
```

1. Write a {name Gamelib.Lab.Thinker}`Thinker`. Its `imagine` makes a whole state from a view and fills the hidden parts by chance. Test it with {name Gamelib.Lab.Thinker.misfits}`Thinker.misfits`. The player gets only the view, so it cannot read hidden cards.
2. Let the players climb a ladder of budgets with {name Gamelib.Lab.climb}`climb`. `question` asks what you want to know, such as the wins of one deck against another. `duel` shows whether more time still helps.
3. Read {name Gamelib.Lab.verdict}`verdict`. `from_ b` says that the result stays the same from the budget `b` on. `moves` says that it still changes. `unsure` asks for more games.
4. Read {name Gamelib.Lab.skillTo}`skillTo`. If the greatest budget still beats the one before, stronger players exist.
5. For a game with bluffs, use {name Gamelib.Lab.Thinker.scholar}`Thinker.scholar` in place of the search. The search does not learn from the bets of the other side.
6. For a long game with players of your own, turn their numbers into knobs. {name Gamelib.Lab.exploit}`exploit` looks for the settings that beat one fixed player. {name Gamelib.Lab.league}`league` lets both sides improve in turns.
7. For more than two roles, such as the six openings of a strategy game, describe them with {name Gamelib.Lab.Roles}`Roles`. {name Gamelib.Lab.Roles.alone}`Roles.alone` tunes one role against all others, {name Gamelib.Lab.Roles.league}`Roles.league` tunes all of them, and {name Gamelib.Lab.Roles.table}`Roles.table` shows each pair.
8. Store the best players that a search finds as data, and check only them in the build. The search itself can take an hour.

Do this before you call a game fair. In one design of this repository, three thieves won about 60 of 100 games against a keeper. Then a search tuned the keeper alone, and the same thieves won fewer than 20.

A search that finds no weak spot proves nothing. Another player can still find one. The numbers hold for these computer players and do not predict people.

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

{name Gamelib.Lab.sweep}`Lab.sweep` shares the seeds between tasks. The rates hold for your rules and your plans, not for real players.
