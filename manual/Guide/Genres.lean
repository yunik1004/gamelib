import VersoManual
import Gamelib.Verification.Balance.Party
import Gamelib.Space.FlatGround.Cells
import Gamelib.Space.FlatGround.Ways
import Gamelib.Simulation.Condition
import Gamelib.Simulation.Momentum
import Gamelib.Simulation.Supply
import Gamelib.Simulation.Turns
import Gamelib.Simulation.Colony
import Gamelib.Simulation.Horde
import Gamelib.Simulation.Masquerade
import Gamelib.Simulation.PartyBattle
import Gamelib.Simulation.Pitch
import Gamelib.Simulation.Warfront
import Gamelib.Space.Sectors.Fight.Check
import Gamelib.Verification.Balance.Lab

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Play a game of your genre" =>
%%%
tag := "genres"
%%%

Each engine of this chapter plays a whole kind of game with computer players. Write your rules and your content as data. Then play many seeds and compare two versions of the design.

An engine draws no picture and no person can play it. Its players are simple rules, so its rates compare versions and do not predict people.
You need an engine only for numbers that a trial must show, such as a win rate, a length or the worth of an item. If no engine fits your rules, {ref "genre-parts"}[build the game from parts]. An engine is such a set of parts with rules that many games share.

Other engines have their own chapters: {ref "balance"}[fights, cards and squads], {ref "maps"}[levels in meters] and {ref "economy"}[factories, farms and growth].

# Build a game that no engine knows
%%%
tag := "genre-parts"
%%%

Write the state, one step and what each seat sees. Take the rest from shared parts. {name Gamelib.Lab.Party}`Lab.Party` seats the players, {name Gamelib.FlatGround}`FlatGround` holds walls and ways, and {name Gamelib.Condition}`Condition` holds stuns and slows.
This example is a game of tag. A catcher hunts a runner who wants to reach a door. A trap near the wall stops the catcher one time. The example plays the same game with and without the trap.

Import `Gamelib.Simulation.Condition`, `Gamelib.Space.FlatGround.Ways`, `Gamelib.Verification.Balance.Party`.

```lean
namespace Genres.Parts
open Gamelib Gamelib.Lab
open FlatGround (Point Way)

def yard : FlatGround := {
  arena := some ⟨(0,0),(3000,2000)⟩
  walls := #[⟨(1000,900),(2000,1100)⟩]}
def ways : Array Way :=
  ((FlatGround.Maze.build yard 100 30).map fun m =>
    #[({maze := m, chases := false} : Way)]).getD #[]
def door : Point := (1200,300)
def trap : Condition := {name := "trap", ticks := 10, holds := true}

structure Tag where
  time : Nat := 0
  bodies : Array Point := #[(300,1000),(2700,1000)]
  held : List (Condition.Active Unit) := []
  trap : Bool := true

def stride (p q : Point) (speed : Nat) : Point :=
  let v := FlatGround.scaled (q.1-p.1) (q.2-p.2) (min speed (p.far q))
  yard.walk p.1 p.2 v.1 v.2 30

/-- The catcher is faster. A catcher in the trap does not move. -/
def step (s : Tag) (moves : Array (Option Point)) : Tag :=
  let go (i speed : Nat) :=
    let p := s.bodies[i]!
    match moves.getD i none with | some q => stride p q speed | none => p
  let a := if Condition.held s.held then s.bodies[0]! else go 0 70
  let b := go 1 60
  let snap := s.trap && a.far (1500,700) < 200
  {s with
    time := s.time+1, bodies := #[a,b], trap := s.trap && !snap
    held := if snap then Condition.add [] trap () else Condition.next s.held}

def tag : Party Tag Point Tag where
  view _ s := s
  step := step
  over s :=
    if s.bodies[0]!.far s.bodies[1]! < 80 then some [0]
    else if s.bodies[1]!.far door < 80 then some [1] else none

def catcher : Player Tag Point := .rule "catcher" fun s =>
  some (FlatGround.toward ways yard 30 s.bodies[0]! s.bodies[1]!)
def runner : Player Tag Point := .rule "runner" fun s =>
  some (FlatGround.toward ways yard 30 s.bodies[1]! door)
def play (b : Player Tag Point) (trap : Bool) :=
  (tag.play #[catcher,b] {trap} (.ofSeed 1) 200).won

-- The trap decides the game. Without it, the catcher is in time.
#guard play runner true == some [1]
#guard play runner false == some [0]
#guard play (.rule "still" fun _ => none) true == some [0]
end Genres.Parts
```

A game with turns takes its order from {name Gamelib.Turns.Table}`Turns.Table`, and a game with goods takes bills and recipes from {name Gamelib.Supply.runs}`Supply.runs`.
In this example each of two seats places one worker in a round, and then both sell. A pit gives clay, and a kiln makes a pot from two clay.

Import `Gamelib.Simulation.Supply`, `Gamelib.Simulation.Turns`, `Gamelib.Verification.Balance.Party`.

```lean
namespace Genres.Pots
open Gamelib Gamelib.Lab
open Turns (Table Moment)
open Supply (get gain spend)

def table : Table := {
  seats := 2
  phases := #[{name := "work"},{name := "sell", mode := .together}]}
/-- The goods are clay, pots and coins. -/
structure State where
  now : Moment := {}
  stock : Array (Array Nat) := #[#[0,0,0],#[0,0,0]]
inductive Move where | pit | kiln | sell

def play (a : Array Nat) : Option Move → Array Nat
  | some .pit => gain a [(0,3)]
  | some .kiln =>
    match Supply.runs (get a) (fun _ => none) [(0,2)] [(1,1)] 2 with
    | .ok n => gain (spend a [(0,2)] n) [(1,1)] n
    | .error _ => a
  | some .sell => gain (spend a [(1,get a 1)]) [(2,5*get a 1)]
  | none => a
def pots : Party State Move State where
  asks s := table.asks (fun _ _ => true) s.now
  view _ s := s
  step s moves := {
    now := table.next (fun _ _ => true) s.now
    stock := s.stock.mapIdx fun i a => play a (moves.getD i none)}
  over s :=
    if s.now.round ≤ 5 then none else
    let coins (i : Nat) := get (s.stock.getD i #[]) 2
    some (if coins 0 = coins 1 then [] else
      if coins 0 < coins 1 then [1] else [0])

def potter (seat : Nat) : Player State Move := .rule "potter" fun s =>
  if table.on s.now "sell" then some .sell else
  some (if get (s.stock.getD seat #[]) 0 < 4 then .pit else .kiln)
def hasty (seat : Nat) : Player State Move := .rule "hasty" fun s =>
  if table.on s.now "sell" then some .sell else
  some (if get (s.stock.getD seat #[]) 0 < 2 then .pit else .kiln)

-- Two full loads in one firing beat a firing after each load.
#guard (pots.play #[potter 0,hasty 1] {} (.ofSeed 1) 100).won == some [0]
#guard (pots.play #[hasty 0,potter 1] {} (.ofSeed 1) 100).won == some [1]
end Genres.Pots
```

Use the players of {ref "balance"}[the balance tools] for games with chance and hidden information, and play many seeds.

# Test the battles of a role-playing game
%%%
tag := "genre-party"
%%%

Use `PartyBattle` for battles from a menu without a board. Write the values, pools, skills and kinds as data. Check the names with `issues`. Then play the same seeds with and without one skill.

Import `Gamelib.Simulation.PartyBattle`.

```lean
namespace Genres.PartyBattle
open Gamelib Gamelib.Lab Gamelib.PartyBattle

def chill : State :=
  {name := "chill", values := [(2,-30)]}
def crypt : Rules := {
  values := #["might","armor","pace"]
  speed := 2
  amount := Blow.ratio 0 1
  luck := (90,110)
  pools := #[{name := "mana"}]
  skills := #[
    {name := "Cut", effects := [Act.harm 20]},
    {name := "Frost", element := "ice"
     costs := [(0,6)]
     effects := [Act.harm 28, Act.give chill 2]},
    {name := "Mend", aim := .friend
     costs := [(0,5)], effects := [Act.heal 45]}]
  kinds := #[
    {name := "Guard", health := 120
     values := #[12,12,8], skills := [(1,"Cut")]},
    {name := "Mage", health := 70
     values := #[10,7,10], caps := #[30]
     skills := [(1,"Cut"),(1,"Frost"),(1,"Mend")]},
    {name := "Ghoul", health := 95
     values := #[13,9,9], skills := [(1,"Cut")]
     resists := [("ice",150)]}]}

def start (r : Rules) (dice : Dice) : Battle :=
  r.start [r.make "Guard", r.make "Mage",
    r.make "Ghoul" (side := 1),
    r.make "Ghoul" (side := 1)] dice
def rate (r : Rules) : Rat :=
  percent (r.many
    (versus (.fair r) (.script r)) (start r) 100)

#guard crypt.issues == []
#guard 80 ≤ rate crypt
-- Frost wins battles. Mend changes nothing here.
#guard rate (crypt.without ["Frost"]) + 30 < rate crypt
#guard rate (crypt.without ["Mend"]) == rate crypt
end Genres.PartyBattle
```

`Brain.fair` compares one action with the next one, and `Brain.script` follows the habits of the enemies. Neither one reads the weakness of a ghoul before the first blow of ice. The trial says that this player wins without Mend just as often. Make the spell stronger or cheaper, or test it with `Brain.sharp`, which looks some turns ahead. The rates hold for these players and 100 seeds.

Use `Journey` for a series of battles, and `PartyTopic.battles`, `PartyTopic.dungeons` and `PartyTopic.duels` for the topics of the brief.

## Give creatures traits and let two fight side by side
%%%
tag := "genre-pairs"
%%%

Write a trait as a {name Gamelib.PartyBattle.State}`State` that belongs to its unit, and write what it does as a {name Gamelib.PartyBattle.Hook}`Hook`. Give each side two places with `slots`. Compare a player who plans both orders together with one who plans them apart.

Import `Gamelib.Simulation.PartyBattle`.

```lean
namespace Genres.Pairs
open Gamelib Gamelib.Lab Gamelib.PartyBattle

def trait (name : String) : State :=
  {name, group := "trait", good := true, shown := false}
/-- Enemies cannot lower the first value of this unit. -/
def proud : State := {trait "proud" with firm := [0]}
def pairs : Rules := {
  values := #["might","armor","pace"]
  speed := 2, tempo := .together
  amount := Blow.ratio 0 1
  -- A blow for both enemies keeps three quarters.
  spread := 75
  -- The owner lowers the might of both enemies at the entrance.
  hooks := [{state := "grim", on := .enters
             does := [{act := .stage 0 (-1), on := .theirs}]}]
  skills := #[
    {name := "Cut", effects := [Act.harm 40]},
    {name := "Wave", aim := .foes, effects := [Act.harm 30]}]
  kinds := #[
    {name := "Lynx", health := 100, values := #[10,10,12]
     skills := [(1,"Cut"),(1,"Wave")], traits := [trait "grim"]},
    {name := "Stag", health := 110, values := #[10,10,9]
     skills := [(1,"Cut"),(1,"Wave")], traits := [proud]},
    {name := "Toad", health := 120, values := #[10,10,6]
     skills := [(1,"Cut"),(1,"Wave")]}]}
#guard pairs.issues ["grim"] == []

def duel (dice : Dice) : Battle :=
  pairs.start [pairs.make "Lynx", pairs.make "Toad",
    pairs.make "Stag" (side := 1),
    pairs.make "Toad" (side := 1)] dice #[{slots := 2},{slots := 2}]
-- The grim look works on the toad and not on the proud stag.
#guard [2,3].map (fun i =>
  ((duel (.ofSeed 1)).unit i).stages.getD 0 0) == [0,-1]
def rate (hero : Brain) : Rat :=
  percent (pairs.many (versus hero (.chance pairs)) duel 40)
#guard rate (.chance pairs) < rate (.partners pairs)
end Genres.Pairs
```

Use {name Gamelib.PartyBattle.Rules.stops}`Rules.stops` for a trait that takes no damage from an element, {name Gamelib.PartyBattle.Rules.forms}`Rules.forms` for a form that a unit takes once in a battle, and {name Gamelib.PartyBattle.Act.retreat}`Act.retreat` for a skill that sends its user home.

## Let a blow come later and throw skills back
%%%
tag := "genre-later"
%%%

Set {name Gamelib.PartyBattle.State.remains}`remains` for a state that belongs to the place and not to the unit. Give its last effect to the caster with {name Gamelib.PartyBattle.Hook.giver}`giver`. Test the blow with a change of places.

Import `Gamelib.Simulation.PartyBattle`.

```lean
namespace Genres.Later
open Gamelib Gamelib.Lab Gamelib.PartyBattle

/-- It hits at the end of the round after this one. -/
def omen : State :=
  {name := "omen", when := .round, remains := true}
/-- Calm skills go back to their user. -/
def mirror : State :=
  {name := "mirror", good := true, mirrors := ["calm"]}
def later : Rules := {
  values := #["might","armor","pace"]
  speed := 2, tempo := .together, swaps := true
  amount := Blow.ratio 0 1
  hooks := [{state := "omen", on := .ends
             does := [Act.harm 60], giver := true
             like := some "Star Fall"}]
  skills := #[
    {name := "Star Fall", element := "star"
     effects := [Act.give omen 2]},
    {name := "Dread", tags := ["calm"]
     effects := [Act.stage 0 (-2)]}]
  kinds := #[
    {name := "Seer", health := 100, values := #[10,10,9]
     skills := [(1,"Star Fall"),(1,"Dread")]},
    {name := "Knight", health := 100, values := #[10,10,5]
     skills := [(1,"Dread")], traits := [mirror]}]}
#guard later.issues == []

/-- The units 0 and 1 against 2 and 3, one on each side. -/
def start : Battle :=
  later.start [later.make "Seer", later.make "Seer",
    later.make "Seer" (side := 1),
    later.make "Knight" (side := 1)]
    (.ofSeed 1) #[{slots := 1},{slots := 1}]
/-- One round. The first side has an order, and the second one too. -/
def round (b : Battle) (x y : Order) : Battle :=
  let still : Brains := fun _ => default
  let b := later.arrange {b with begun := true}
    ((b.active.zip [x,y]))
  later.endRound still ((List.range 2).foldl
    (fun b _ => later.step still b) b)

def cast : Battle := round start (.use 0 2) .pass
-- The star hits the unit that stands there now.
#guard let b := round cast .pass (.swap 3)
  (b.unit 2).health == 100 && (b.unit 3).health == 40
-- The mirror sends the dread back to the seer.
#guard let b := round (round start .pass (.swap 3)) (.use 1 3) .pass
  (b.unit 0).stages[0]! == -2 && (b.unit 3).stages[0]! == 0
end Genres.Later
```

The unit in the place takes the blow, also if it came a moment before. The caster need not stand on the field.

# Test a run against many enemies
%%%
tag := "genre-horde"
%%%

The brief asks for a lawn with one weapon, one enemy and three upgrades. A new player must lose more often than a strong one, and a player who stands still must lose.
Write the parts as data, look for mistakes with {name Gamelib.Horde.issues}`issues`, and then compare the skills on the same seeds.

Import `Gamelib.Simulation.Horde`.

```lean
namespace Genres.Horde
open Gamelib Gamelib.Horde
def second := 20
def seeds : Weapon := {name := "seeds", every := 12, spread := 90
                       shot := {damage := 12, speed := 1200, life := 30, radius := 400}}
def beetle : Foe := {name := "beetle", health := 20, radius := 800, speed := 160
                     touch := 9, drops := [("dew",1000)]}
def upgrades : Array Upgrade := #[
  {name := "strong seeds", most := 3, apply := fun _ k => {k with might := k.might+30}},
  {name := "quick seeds", most := 3, apply := fun _ k => {k with pace := k.pace+25}},
  {name := "good boots", most := 3, apply := fun _ k => {k with speed := k.speed*110/100}}]
def minute : Stage := {goal := .survive (60*second), power := fun t => 100+t/10, spawns := [
  {foe := "beetle", until_ := 60*second, every := 15, count := 3, place := .around 30000, cap := some 80}]}
def game : Horde := {foes := #[beetle], pickups := #[{name := "dew", gifts := [.wit 1]}]
                     upgrades, stages := #[minute]
                     rules := {view := (32000,20000), leash := some 42000}}
def gardener : Kit := {health := 60, speed := 280, radius := 700, magnet := 4500, weapons := #[seeds]}
#guard issues game [gardener] == []
def nights (s : Skill) (style : Style := {}) (plan : Plan := {}) : List Report :=
  sample game #[{kit := gardener, player := pilot s style plan}] 24
#guard rate (nights (.fresh second)) ≤ rate (nights (.strong second))
#guard rate (nights (.strong second) {still := true}) = 0
#guard blame (nights (.fresh second)) == [("beetle",100)]
-- Twelve shots in a ring each second, from the middle of a small screen.
def ring : Weapon := {name := "ring", every := second, count := 12, spread := 300, aim := .fixed 0
                      shot := {damage := 1, speed := 300, radius := 400, life := 200}}
def rings : Pattern := {nozzles := [{weapons := [ring], at_ := fun _ => (12000,8000)}]
                        arena := {low := (0,0), high := (24000,24000)}
                        ticks := 5*second, radius := 300, speed := 280}
#guard (rings.dodge 800 4 (some (12000,20000))).passes
end Genres.Horde
```

{name Gamelib.Horde.blame}`blame` tells which enemy took the health. {name Gamelib.Horde.credit}`credit` tells which weapon did the damage.
{name Gamelib.Horde.Pattern.dodge}`Pattern.dodge` finds a way through the rings. This proves that a way exists. It does not show that a person finds it.
The sample has 24 games for each skill, so a small difference means nothing.

# Compare units for the same price
%%%
tag := "genre-warfront"
%%%

Describe each unit once. {name Gamelib.Warfront.Rules.counters}`Rules.counters` lets armies of one kind each fight for the same price. {name Gamelib.Warfront.Counters.rulers}`Counters.rulers` names the units that lose to nobody, and {name Gamelib.Warfront.Counters.answers}`Counters.answers` gives the best answer to each unit.
The table says nothing about mixed armies or about units that arrive one by one, so test those with {name Gamelib.Warfront.War.clash}`War.clash` and with whole matches.

Import `Gamelib.Simulation.Warfront.Battle`.

```lean
namespace Genres.Warfront
open Gamelib Gamelib.Warfront

def spear : Kind := {name := "spear", health := 80, speed := 20, worth := 60
                     attacks := [{damage := 9, every := 10, range := 70, harm := "point"}]}
def rider : Kind := {name := "rider", health := 170, speed := 35, radius := 50, worth := 120
                     hide := "horse", attacks := [{damage := 16, every := 9, range := 50}]}
def archer : Kind := {name := "archer", health := 45, speed := 20, worth := 70
                      attacks := [{damage := 16, every := 12, range := 500, flies := 90}]}
def rules : Rules := {kinds := #[spear,rider,archer]
                      passes := fun harm hide => if harm == "point" && hide == "horse" then 220 else 100}

-- No mistake in the data, and no unit beats both others for the same price.
#guard rules.issues == []
def table : Counters := rules.counters ["spear","rider","archer"] 840
#guard table.rulers == []
#guard table.answers == [("spear","archer"),("rider","spear"),("archer","rider")]

-- Two mixed armies on an open field of 30 by 30 meters.
def war : War := rules.on {wide := 3000, deep := 3000}
def fight : Clash :=
  war.clash [{kind := "spear", count := 5},{kind := "archer", count := 5}] [{kind := "rider", count := 5}]
#guard fight.ended && 0 < fight.score
end Genres.Warfront
```


# Test a match between teams of shooters
%%%
tag := "genre-teams"
%%%

Give each hero a team in {name Gamelib.Sectors.Fight.Rules.teams}`teams` and a pack in {name Gamelib.Sectors.Fight.Rules.kits}`kits`. Choose a {name Gamelib.Sectors.Fight.Goal}`Goal`. Read the mistakes in the rules with {name Gamelib.Sectors.Fight.Game.issues}`Game.issues` before the first match.

Import `Gamelib.Space.Sectors.Fight.Check`, `Gamelib.Verification.Balance.Lab`.

```lean
namespace Genres.Crews
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight

def body : Body :=
  {height := 56, eye := 41, radius := 16, step := 24}
def yard : Sectors String := {rooms := [
  {name := "yard", shape := Menu.Shape.box 0 0 1600 640
   floor := 0, ceiling := 160}]}
def level : Site := yard.site body id
def rifle : Gun := {name := "rifle", strike := {
  times := 10, sides := 1, reach := .line 0.02
  frames := #[(5,1)]}}
/-- It heals friends and cannot hurt a rival. -/
def lamp : Gun := {name := "lamp", strike := {
  times := 14, sides := 1, reach := .touch 400
  frames := #[(5,1)], mends := true}}
def hero (gun : Nat) (health : Nat := 100) : Pack :=
  {health, ammo := #[], guns := #[gun = 0, gun = 1]}
def middle : Zone := {
  name := "middle", at_ := ⟨800,320⟩, reach := 120, take := 70}
/-- `last` is the third hero of team 1. -/
def rules (last : Pack) : Rules := {
  fresh := hero 0, versus := true, friendly := 0
  passes := true, teams := #[1,1,1,2,2,2]
  kits := #[hero 0, hero 0, last] ++ Array.replicate 3 (hero 0)
  starts := #[⟨100,160⟩,⟨100,320⟩,⟨100,480⟩,
    ⟨1500,160⟩,⟨1500,320⟩,⟨1500,480⟩]
  homes := #[{team := 1},{team := 1},{team := 1},
    {team := 2},{team := 2},{team := 2}]
  back := some 105
  -- A team that holds the middle for ten seconds wins.
  goal := some (.control #[middle] 350)}
def stage : Stage := {
  site := level, start := ⟨100,320⟩, exit := ⟨100,320⟩
  posts := #[], loot := #[]}
def player : Player := {
  react := 10, aim := 0.03, dodge := 50, turn := 0.3}
def match_ (last : Pack) (seed : Nat) : Match :=
  playCrew stage #[rifle, lamp] (rules last)
    (Array.replicate 6 player) (.ofSeed seed) 6300

/-- The wins of team 1 in 40 matches. -/
def wins (last : Pack) : Nat :=
  (Lab.sweep 40 (match_ last)).countP (·.victor = 1)
-- Here the lamp is worth more than a third rifle.
#guard 5 < wins (hero 0) && wins (hero 0) < wins (hero 1)
-- A hero that falls at once is a gap in the team.
#guard wins (hero 0 10) < wins (hero 0)

def game (r : Rules) : Game := {stage with
  guns := #[rifle, lamp]
  players := Array.replicate 6 player, rules := r}
#guard (game (rules (hero 1))).issues == []
-- Six heroes and only five teams.
#guard (game {rules (hero 1) with teams := #[1,1,1,2,2]}).issues
  == [.count "teams" 5 6]
end Genres.Crews
```

For a match of many squads on a level that gets smaller, set {name Gamelib.Sectors.Fight.Rules.rings}`rings`, {name Gamelib.Sectors.Fight.Rules.lands}`lands` and {name Gamelib.Sectors.Fight.Rules.down}`down` in place of the goal.

The heroes are computer players. Friends shoot at the same rival, and a hero with a long gun looks for an upper floor. They do not talk, set traps or plan a way around the rivals. So the result compares versions of your rules. It does not tell how people will play.

# Add upper floors, jumps and things to drive
%%%
tag := "genre-height"
%%%

Hang a {name Gamelib.Sectors.Deck}`Deck` in the rooms for a bridge, a balcony or a crate. Set {name Gamelib.Sectors.Fight.Stage.air}`air`, and prepare the site with the height of the best jump. Then heroes jump, fall and get pushed, and shots have a height.

Import `Gamelib.Space.Sectors.Fight.Check`.

```lean
namespace Genres.Height
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight

def body : Body :=
  {height := 56, eye := 41, radius := 16, step := 24}
/-- The balcony is 96 units high. No crate leads up. -/
def hall : Sectors String := {
  rooms := [{
    name := "hall", shape := Menu.Shape.box 0 0 1024 512
    floor := 0, ceiling := 400}]
  decks := [{
    name := "balcony"
    shape := Menu.Shape.box 480 0 96 512, floor := 96}]}
#guard hall.issues body == []
def air : Air := {gravity := 0.5, jump := 7.75}
#guard 60 < air.rise && air.rise < 61

def fist : Gun := {name := "fist", strike := {
  times := 1, sides := 1, reach := .touch 60
  frames := #[(9,1)]}}
def pack (jumps : Nat) : Pack :=
  {health := 100, ammo := #[], guns := #[true], jumps}
/-- A zone on the balcony. -/
def nest : Zone := {
  name := "nest", at_ := ⟨528,256⟩, reach := 60
  take := 35, high := some 96}
def rules (jumps : Nat) : Rules := {
  fresh := pack jumps, versus := true, teams := #[1,2]
  kits := #[pack jumps, pack 1]
  goal := some (.control #[nest] 70)}
def stage : Stage := {
  site := hall.site body id 120, air := some air
  start := ⟨64,64⟩, exit := ⟨64,64⟩
  posts := #[], loot := #[]}
def player : Player :=
  {react := 10, aim := 0, dodge := 50, turn := 0.3}
/-- Both heroes walk to the balcony and never fight. -/
def meek : Player := {player with react := 9999}
def victor (jumps : Nat) : Nat :=
  (playCrew stage #[fist] (rules jumps) #[meek,meek]
    (.ofSeed 1) 1000).victor
-- One jump is too low. A second jump in the air is enough.
#guard victor 1 = 0 && victor 2 = 1

def game (air : Option Air) : Game := {stage with
  guns := #[fist], players := #[meek,meek]
  rules := rules 2, air}
#guard (game (some air)).issues == []
#guard (game none).issues == [.grounded "pack of hero 0"]
end Genres.Height
```

Give a power {name Gamelib.Sectors.Fight.Act.leap}`Act.leap` for a great jump and an effect with {name Gamelib.Sectors.Fight.Effect.soars}`soars` for a flight. An attack with {name Gamelib.Sectors.Fight.Strike.push}`push` throws bodies away, and {name Gamelib.Sectors.Fight.Strike.arc}`arc` bends the way of a grenade.

For a thing that heroes drive, give a {name Gamelib.Sectors.Fight.Foe}`Foe` a {name Gamelib.Sectors.Fight.Ride}`Ride`. Prepare the level once more for its body and pass it as {name Gamelib.Sectors.Fight.Stage.roads}`roads`. The driver and its friends sit in the thing, and it takes the shots for them. For a plane with parachutes, set {name Gamelib.Sectors.Fight.Rules.flight}`flight` together with `lands`.

# Add water, ladders and cables
%%%
tag := "genre-water"
%%%

Give a room the kind {name Gamelib.Sectors.Kind.water}`water` with its depth. Its floor is the surface. Add each ladder or cable as a {name Gamelib.Sectors.Rope}`Rope` with the heights of its two ends. Then compare the times of the ways, and remove a part to see if the level still works.

Import `Gamelib.Space.Sectors.Fight.Check`.

```lean
namespace Genres.Water
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight

def body : Body :=
  {height := 56, eye := 41, radius := 16, step := 24}
def room (name : String) (x w : Rat)
    (floor : Rat := 0) (kind : Kind := .plain) :
    Room String := {
  name, shape := Menu.Shape.box x 0 w 400
  floor, ceiling := 640, kind}
/-- A river lies before a tower that only a ladder reaches. -/
def bank (depth : Rat) : Sectors String := {
  rooms := [
    room "shore" 0 400,
    room "river" 400 800 0 (.water depth),
    room "bank" 1200 400,
    room "tower" 1600 200 300]
  ropes := [{
    name := "ladder", speed := 4
    a := ⟨1570,200⟩, b := ⟨1640,200⟩
    low := 0, high := 300}]}
#guard (bank 100).issues body == []
#guard ({bank 100 with ropes := []}).issues body ==
  [.sealed "tower"]

def fist : Gun := {name := "fist", strike := {
  times := 1, sides := 1, reach := .touch 60
  frames := #[(9,1)]}}
def pack : Pack :=
  {health := 100, ammo := #[], guns := #[true]}
def top : Zone := {
  name := "top", at_ := ⟨1700,200⟩, reach := 90
  take := 35, high := some 300}
def rules : Rules := {
  fresh := pack, versus := true, teams := #[1,2]
  kits := #[pack, pack]
  goal := some (.control #[top] 70)}
def stage (depth : Rat) : Stage := {
  site := (bank depth).site body id
  start := ⟨64,64⟩, exit := ⟨64,64⟩
  posts := #[], loot := #[]}
/-- Both heroes go to the tower and never fight. -/
def meek : Player :=
  {react := 9999, aim := 0, dodge := 50, turn := 0.3}
def crossing (depth : Rat) : Match :=
  playCrew (stage depth) #[fist] rules #[meek,meek]
    (.ofSeed 1) 3000
def swum (depth : Rat) : Nat :=
  ((crossing depth).heroes.map (·.swam)).sum
def climbed (depth : Rat) : Nat :=
  ((crossing depth).heroes.map (·.roped)).sum
-- Heroes walk through shallow water and swim in deep water.
#guard swum 16 = 0 && 0 < swum 100
#guard 0 < climbed 16 && 0 < climbed 100
end Genres.Water
```

To give the river a current, add its way on each tick to {name Gamelib.Sectors.Kind.water}`water`. Compare the cost of the way in both directions. A current that is too strong cuts off the way back.

Continue in the same file.

```lean
namespace Genres.Water
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight

/-- The cost of the way over the river and back. -/
def ways (flow : Rat) : Option Nat × Option Nat :=
  let river := {bank 100 with
    rooms := (bank 100).rooms.map fun (r : Room String) =>
      if r.name == "river"
      then {r with kind := .water 100 ⟨flow,0⟩} else r}
  let s := river.site body id
  let cost (a b : Float) : Option Nat := do
    let (x,y) := (← s.stand ⟨a,200⟩,← s.stand ⟨b,200⟩)
    return (← s.route x y []).1
  (cost 300 1300,cost 1300 300)
#guard (ways 1).2.any fun back => (ways 1).1.any (· < back)
#guard (ways 4).1.isSome && (ways 4).2.isNone

/-- A crate that a hero builds under its own feet. -/
def crate : Foe := {
  name := "crate", kin := "crate", health := 200
  stride := 0, beat := 0, radius := 24, height := 48
  pain := 0, flinch := 0, carries := true}
def climber : Pack := {pack with powers := #[{
  name := "crate", acts := [.build "crate" 0 none]
  moment := .ledge, cool := 100}]}
def loft : Sectors String := {
  rooms := [room "yard" 0 1200, room "cell" 2000 300]
  decks := [{
    name := "loft", shape := Menu.Shape.box 700 0 200 400
    floor := 100}]}
def goal : Goal := .control #[{
  name := "loft", at_ := ⟨800,200⟩, reach := 90
  take := 35, high := some 100}] 1
/-- The first hero wants to get onto the loft. The other one waits in a cell. -/
def lofty (kit : Pack) : Match :=
  playCrew {
    site := loft.site body id 120
    start := ⟨100,200⟩, exit := ⟨100,200⟩
    posts := #[{foe := crate, at_ := ⟨64,64⟩, reserve := true}]
    loot := #[]
    air := some {gravity := 0.5, jump := 7.75}}
    #[fist] {rules with
      goal := some goal, kits := #[kit,pack]
      starts := #[⟨100,200⟩,⟨2100,200⟩]
      homes := #[{team := 1},{team := 2}]}
    #[meek,meek] (.ofSeed 1) 1500
-- One jump is 60 units high, and the loft is 100 units high.
#guard (lofty climber).victor = 1 && (lofty pack).victor = 0
end Genres.Water
```

A thing with {name Gamelib.Sectors.Fight.Foe.carries}`carries` holds the heroes that stand on it. With {name Gamelib.Sectors.Fight.Moment.ledge}`ledge`, a computer player builds it only before a floor that its jumps do not reach. Prepare the site for the jump and the crate together.

Set the breath and the guns of swimmers with {name Gamelib.Sectors.Fight.Stage.swim}`swim`. For a boat, set {name Gamelib.Sectors.Fight.Ride.sails}`sails` in the {name Gamelib.Sectors.Fight.Ride}`Ride` of a thing. For a gun on a car, set {name Gamelib.Sectors.Fight.Ride.turret}`turret`.

For a trap, give a thing {name Gamelib.Sectors.Fight.Foe.trips}`trips` and a burst, and let a power build it. {name Gamelib.Sectors.Fight.Foe.veiled}`veiled` hides it from rivals that are far away. With {name Gamelib.Sectors.Fight.Rules.waves}`waves`, dead heroes come back together.

# Test a team sport
%%%
tag := "genre-pitch"
%%%

Use `Pitch` for two sides with one ball. Write the field, the clock and the starts of play as data. Take the chances from `Odds.usual` for a first version. Check the data with `issues`. Then play many matches and read who wins and why.

Import `Gamelib.Simulation.Pitch`.

```lean
namespace Genres.Pitch
open Gamelib Gamelib.Pitch Gamelib.Lab

/-- Three players, walls on all sides, two minutes.
Ten ticks are a second. -/
def street : Rules := {
  field := {
    long := 12000, wide := 7000
    sides := .wall 600, ends := .wall 600
    goals := #[{frame := .mouth 1200 1500}]}
  team := 3
  odds := (Odds.usual 8000 20000).fair
  timer := {
    length := 1200
    ties := [.extra 600 true, .shots 3 5000]}
  restart := fun _ =>
    {place := .center, delay := 20, away := 2000}}

/-- One player waits in front. -/
def poach : Tactic := {
  name := "poach"
  shape := shape [(-700,0),(-200,300),(600,0)]}
/-- All players go to the ball. -/
def crowd : Tactic :=
  {poach with name := "crowd", press := 3}
def players (t : Tactic) : Team :=
  {squad := .replicate 3 {}, coach := {tactic := t}}
def kickabout : Pitch.Match :=
  ⟨street, players poach, players crowd⟩
def bare : Pitch.Match := {kickabout with
  rules := {street with
    field := {street.field with goals := #[]}}}

#guard kickabout.issues == []
#guard bare.issues.contains .noGoal

def reports : List Match.Report := kickabout.trial 60
#guard reports.all fun r =>
  r.ended && r.winner.isSome
-- At least three different causes give scores.
#guard 3 ≤ (causes reports).length
-- The side that starts has no great advantage.
#guard 1/4 < openers reports && openers reports < 3/4
end Genres.Pitch
```

`causes` lists how the side got the ball before each score. `duels` plays each pair of tactics, and `unanswered` names a tactic that nobody beats. The rates hold for these computer players and 60 seeds. Play more seeds before you change a number.

Use `SportTopic.matches_`, `SportTopic.powers`, `SportTopic.contact`, `SportTopic.blocks` and `SportTopic.leagues` for the topics of the brief.

# Test a management game with people
%%%
tag := "genre-colony"
%%%

Describe goods, needs, buildings and people in a {name}`Gamelib.Colony`. Then let a plan play many seeds. The report tells why people died, so you know which number to change. See {name}`Gamelib.Colony.Report.why` for the chain behind the first death and {name}`Gamelib.Colony.issues` for mistakes in the data.

Import `Gamelib.Simulation.Colony`.

```lean
namespace Genres.Colony
open Gamelib Gamelib.Colony

/-- A camp that must live through one winter. A tick is a day. -/
def camp : Colony where
  goods := [{name := "wood"},{name := "meal", limit := some 60}]
  needs := [
    {name := "food", falls := 30, seek := 70, harm := 15},
    {name := "warmth", falls := 10, harm := 10,
      rates := [("winter",300)]}]
  kinds := [
    {name := "fire", serves := [
      {fills := [("warmth",60)], uses := [("wood",1)]}]},
    {name := "woodcutter", cost := [("wood",5)], labor := 120,
      slots := 2, job := "cut", recipes := [
        {gives := [("wood",1)], minutes := 60}]},
    {name := "hunter", cost := [("wood",5)], labor := 120,
      slots := 2, job := "hunt", recipes := [
        {gives := [("meal",1)], minutes := 100,
          rates := [("winter",50)]}]}]
  anywhere := [{fills := [("food",40)], uses := [("meal",1)]}]
  cycles := [[("summer",20),("winter",20)]]
  sites := grid 3 2
  people := List.replicate 3 {name := "settler"}
  stock := [("wood",30),("meal",12)]
  built := [("fire",0)]
  span := 600
  daily := true
  rough := 0
  limit := 40

def cutters (hunters : Nat) : Player := plan camp.game "camp"
  [.build "hunter" hunters,.build "woodcutter"]

#guard camp.issues == []
-- With a hunter, all three live. Without one, they starve.
#guard rate (camp.game.sample (cutters 1) 20) == 100
#guard causes (camp.game.sample (cutters 0) 20) == [("food",60)]
-- The report names the chain behind the first death.
#guard (camp.game.play (cutters 0) 1).why camp.game ==
  some (["food","meal","nobody makes meal"],false)
end Genres.Colony
```

Compare the wins with and without one building on the same seeds with {name}`Gamelib.Colony.without`. The plans are simple rules, so compare versions of your design and do not predict people.

# Add a rule that an engine does not know
%%%
tag := "genre-rule"
%%%

{name Gamelib.Colony.Game.party}`Colony.Game.party` and {name Gamelib.Horde.party}`Horde.party` give one tick of an engine as a {name Gamelib.Lab.Party}`Lab.Party`. Put your own `step` around it, or let a player of your own play.
Here thieves empty the stock of the camp each night. The engine has no thieves.

Continue in the same file.

```lean
namespace Genres.Colony
open Gamelib Gamelib.Colony

def thieves : Lab.Party Run (List Order) World :=
  let p := camp.game.party
  {p with step := fun x orders =>
    let x := p.step x orders
    {x with world := {x.world with stock := x.world.stock.map fun _ => 0}}}
def nights (g : Lab.Party Run (List Order) World) : Option (List Nat) :=
  (g.play #[(cutters 1).lab] (camp.game.begin_ 1) (.ofSeed 1) 1000).won

#guard nights camp.game.party == some [0]
#guard nights thieves != some [0]
end Genres.Colony
```

Other engines ask their players in the middle of a step, so they have no such form. Change the data and the hooks of their rules instead.
For shots in a game of your own, {name Gamelib.Projectile.Ball.tick}`Projectile.Ball.tick` moves bullets, blades and beams and lists their hits. {name Gamelib.FlatGround.Grid.push}`FlatGround.Grid.push` keeps the bodies of a crowd apart.
For an army on a large ground, {name Gamelib.FlatGround.Cells.steer}`FlatGround.Cells.steer` keeps one map of distances for each goal, and {name Gamelib.FlatGround.jostle}`FlatGround.jostle` lets some bodies stand firm.
For a ball, a cart or a puck, {name Gamelib.Momentum.Motion.roll}`Momentum.Motion.roll` moves a ball between walls, {name Gamelib.Momentum.steer}`Momentum.steer` limits the change of speed, and {name Gamelib.Momentum.collide}`Momentum.collide` lets two bodies crash by their masses.

# Test a game with secret roles
%%%
tag := "genre-masquerade"
%%%

Describe teams, roles, the cards for each table size, the phases of a round and the goals in a {name}`Gamelib.Masquerade`. Computer players then talk in claims, lie and vote. Read {name}`Gamelib.Masquerade.issues` for mistakes in the data and {name}`Gamelib.Masquerade.worth` for the effect of one role.

Import `Gamelib.Simulation.Masquerade`.

```lean
namespace Genres.Masquerade
open Gamelib Gamelib.Masquerade

/-- Two foxes hide among the farmers. A dog can sniff
one player each night. -/
def coop : Masquerade := {
  sizes := [6,7]
  cast := {
    teams := #[⟨"farm",true⟩,⟨"foxes",false⟩]
    roles := #[
      {name := "farmer", team := 0},
      {name := "dog", team := 0, acts := [.look [["fox"]]]},
      {name := "fox", team := 1, sees := [["fox"]],
        acts := [.strike]}]}
  cards := fun n => ["fox","fox","dog"] ++
    List.replicate (n-3) "farmer"
  round := [({} : NightRule).phase,({} : TalkRule).phase,
    ({tie := some .nobody} : VoteRule).phase]
  goals := [
    .team "no fox" 0 fun b s => Goal.gone b s (·.hunters),
    .team "too many foxes" 1 fun b s =>
      Goal.parity b s (·.hunters)]}

def games (g : Masquerade) (k : Skill) : List Result :=
  g.trial 7 (fun _ _ => k) 200

#guard coop.issues == []
-- With the same skill on both sides, the farm gains more
-- from good play than the foxes.
#guard coop.teamRate (games coop .novice) 0 <
  coop.teamRate (games coop .expert) 0
-- The dog is worth more than 10 of 100 games.
#guard 1/10 < (coop.worth "dog" "farmer" 0 7
  (fun _ _ => .expert)).1
-- A vote without a rule for a tie is a mistake.
#guard ({coop with round := [
  ({tie := none} : VoteRule).phase]}).issues ==
  [.noTie "vote"]
end Genres.Masquerade
```

Use {name}`Gamelib.Masquerade.away` for the time without a turn and {name}`Gamelib.Masquerade.tells` for claims that are too safe or too strong. The players know nothing about tone or friendship, so let people play before you trust a win share.
