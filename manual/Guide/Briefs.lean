import VersoManual
import Gamelib.Tactic.Brief.Aims
import Gamelib.Tactic.Brief.Flow
import Gamelib.Tactic.Brief.World.Guard
import Gamelib.World

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Write a brief for a game" =>
%%%
tag := "briefs"
%%%

A brief is a Lean file with the whole design of a game: content, rules, computer players and a list of rows for the reader. Lean checks the brief each time you change a number.

One check, {name Gamelib.DesignDoc.guardWorldBrief}`guardWorldBrief`, works for every mix of rules. It looks at the words that your game uses and asks the questions that follow from them. Nobody has to choose a list of topics for ships, shops or fights.

1. *Choose the rules.* Join them with `++`. {ref "world"}[Build a game from rules] shows how.
2. *Write the content as data.* Make things, areas and lists of attacks or recipes. Put the numbers that decide the balance into one structure.
3. *Write computer players as rules.* Write more than one plan, so that you can compare them.
4. *Describe the game* with {name Gamelib.World.Check.Game}`Check.Game`: the rules, the start for a seed, the time limit, the end and the sides.
5. *Look at real runs.* {name Gamelib.World.Check.Game.look}`Game.look` plays them, and {name Gamelib.World.Check.Game.faults}`Game.faults` lists the problems. Each one has a key.
6. *Repair each problem, or excuse its key with a reason.* An excuse without a problem is an error too.
7. *Write the rows.* A row has a sentence for the reader, links to the definitions and samples. A sample is a calculation that fails if the design changes for the worse.
8. *Run `guardWorldBrief`.* Each missing topic comes with its questions. Write a row for it and name the row in `answers`.
9. *Run {name Gamelib.DesignDoc.guardBriefAims}`guardBriefAims` and {name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow`.* They check what each row is for, and the order in which a player learns.
10. *Let people play.* No check replaces this step.

The sections below build one brief. A pilot steers a ship out of the harbor and sells knives. Two sailors fight on its deck for a watch.

# Write the content
%%%
tag := "brief-content"
%%%

Import `Gamelib.Tactic.Brief.Aims`, `Gamelib.Tactic.Brief.Flow`, `Gamelib.Tactic.Brief.World.Guard`, `Gamelib.World`.

```lean
namespace Voyage
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Fight Gamelib.World.Check

/-- The numbers that the balance depends on. -/
structure Numbers where
  health : Nat := 60
  fist : Nat := 4
  knife : Nat := 11
  price : Nat := 3
  deriving Repr, Inhabited
def numbers : Numbers := {}
def knobs : List (Lab.Knob Numbers) := [
  {name := "health", get := (·.health), set := fun n v => {n with health := v.toNat}
   low := 40, high := 90},
  {name := "price", get := (·.price), set := fun n v => {n with price := v.toNat}, low := 1, high := 4}]

def sea : Area where
  name := "sea"
  kind := "water"
  at_ := ⟨0,0,-20⟩
  size := ⟨400,400,40⟩
  density := 1000
  drag := 0.3
def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]
def punch (n : Numbers) : Attack := {verb := "punch", amount := n.fist.toFloat, reach := 1.2}
/-- The stab is stronger and slower, and it needs a knife. -/
def stab (n : Numbers) : Attack := {
  verb := "stab", amount := n.knife.toFloat, reach := 1.2
  windup := 0.3, recovery := 0.5, needs := some "knife"}
def person (name side : String) (x y : Float) (health : Nat) (goods : List (String × Nat)) : Thing where
  name
  side
  goods
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_ := ⟨x,y,2.7⟩}
  stats := [("walk",3),("swim",1)]
  meters := [("health",⟨health.toFloat,health.toFloat,0⟩)]
/-- One sailor can be a little weaker. The seed says who and by how much. -/
def start (n : Numbers) (seed : Nat) : World :=
  let luck := 4 + seed*7 % 11
  let (ada,bo) := if seed % 2 == 0 then (n.health-luck,n.health) else (n.health,n.health-luck)
  {areas := #[sea], things := #[ship, person "pilot" "ship" (-3) 0 n.health [("knife",2)],
    person "ada" "red" (-2) (-0.6) ada [("coin",3)], person "bo" "blue" (-2) 0.6 bo [("coin",3)]]}
```

# Write players and the game
%%%
tag := "brief-game"
%%%

Continue in the same file.

```lean
/-- What a sailor does: buy a knife and stab, punch at once, or do nothing. -/
inductive Plan where | buyer | boxer | idle deriving Repr, BEq, Inhabited
def sailor (n : Numbers) (who : Id) (foe : String) (plan : Plan) : Rule Unit :=
  .of s!"sailor {who}" fun w => Id.run do
    let (some t,some foe) := (w.thing? who,(w.find? foe).bind w.thing?) | return #[]
    let order (verb : String) : Change := .order {who, verb, aim := foe.at_ - t.at_}
    match plan with
    | .idle => return #[]
    | .boxer => return #[order "punch"]
    | .buyer =>
      if 0 < t.count "knife" then return #[order "stab"]
      let what := s!"{n.price} coin for 1 knife"
      if w.steps % 20 == 1 then return #[.order {who, verb := "offer", target := some 1, what}]
      return #[order "punch"]
/-- The pilot takes the seat, steers out of the harbor and sells for the price. -/
def pilot (n : Numbers) : Rule Unit := .of "pilot" fun w =>
  let steer : Order := if w.steps == 1 then {who := 1, verb := "board", target := some 0}
    else {who := 1, verb := "go", aim := ⟨1,0,0⟩}
  #[.order steer] ++ w.events.filterMap fun e => do
    guard (e.kind == "offer")
    let (gives,_) ← Offer.read? e.what
    guard (n.price ≤ (← gives.lookup "coin"))
    return .order {who := 1, verb := "accept", target := some (← e.who)}

def crew (n : Numbers) :=
  walk ++ fluid ++ strikes [punch n,stab n] ++ ride ++ trade ++ mortal ++ pilot n
def sides : List String := ["red","blue"]
def game (n : Numbers) (red blue : Plan) := ({
  rules := crew n ++ sailor n 2 "bo" red ++ sailor n 3 "ada" blue
  start := start n
  limit := 20
  sides
  worth w s := ((w.all.find? fun (_,t) => t.side == s).map fun (_,t) => t.level "health").getD 0
  over w :=
    let left := sides.filter fun s => w.all.any fun (_,t) => t.side == s
    if left.length == 2 then none else some left} : Game _)
def duel := game numbers .buyer .boxer
def seen : Seen := duel.look [0,1,2]
/-- A player notices hits, deals and losses. -/
def tempo : Pace := {
  shortest := 2, longest := 15, quiet := 3, stall := 5, crowd := 20
  counts := fun e => ["hit","dealt","gone"].contains e.kind}
```

# Measure the choices
%%%
tag := "brief-trials"
%%%

The world does not hold the controls or the texts. Write them as tables, so that the rows can read them.

Continue in the same file.

```lean
/-- All situations that the red sailor can reach with three choices, against a boxer. -/
def hunt := ({
  rules := crew numbers ++ sailor numbers 3 "ada" .boxer
  start := duel.begin_ 0
  choices := #[
    .once "buy" 0.3 #[{who := 2, verb := "offer", target := some 1, what := "3 coin for 1 knife"}],
    .hold "punch" 1.5 #[{who := 2, verb := "punch", aim := ⟨0,1,0⟩}],
    .hold "stab" 1.5 #[{who := 2, verb := "stab", aim := ⟨0,1,0⟩}]]
  key w := toString (w.all.toList.map fun (_,t) => (t.name,(t.level "health").round,t.goods))
  goal w := (w.find? "bo").isNone
  over w := (w.find? "ada").isNone
  most := 200} : Search _)
def found : Found := hunt.explore

def plans : Rates := .of [("buyer",Plan.buyer),("boxer",.boxer),("idle",.idle)]
  [("buyer",Plan.buyer),("boxer",.boxer)] 24 fun a b k => (game numbers a b).wins "red" k
def fair : Fair := {sides, margin := 1/5}
def mirror : List Result := (game numbers .boxer .boxer).results 40

/-- Each control with its order. Two presses at once give two orders. -/
def controls : List (String × String) := [
  ("left stick","go"),("button a","punch"),("button b","stab"),("button c","offer")]
/-- The text, the greatest number of letters on its line, and the meaning. -/
def words : List (String × Nat × String) := [("Buy a knife (3)",24,"the price"),
  ("Stab 11",12,"points of a stab"),("Punch 4",12,"points of a punch")]
/-- The size in meters and the color of each thing. -/
def looks : List (String × Float × String) := [
  ("ship",10,"brown"),("pilot",1.8,"gray"),("ada",1.8,"red"),("bo",1.8,"blue")]
/-- What the game keeps after each duel. Nothing stays from a duel that stops in the middle. -/
def saved : List String := ["won duels","controls"]
/-- Help for players: the setting and what it does. -/
def help : List (String × String) := [("hold to punch","one press repeats the blow"),
  ("stripes","the two sides have a pattern besides the color"),("slow","everything takes twice as long")]
```

# Write the rows and run the checks
%%%
tag := "brief-rows"
%%%

The field `faults` takes the problems of all checks that you use. `shown` names the parts that the world does not hold. `answers` names the rows of each topic.

Continue in the same file.

```lean
open Gamelib.DesignDoc

inductive Key where | goal | ship | sailors | trade | balance | start | device
  deriving BEq, DecidableEq, Repr
instance : ToString Key := ⟨fun k => ((reprStr k).splitOn ".").getLastD ""⟩
def keys : List Key := [.goal,.ship,.sailors,.trade,.balance,.start,.device]

def flow : DesignDoc.Flow where
  beats := [
    {name := "walk on deck", seconds := 20, role := .teach, skill := "punch", strain := 1
     reward := "the first hit", story := "the ship leaves the harbor", art := ["ship","sea"]},
    {name := "first duel", seconds := 15, role := .test, skill := "punch", strain := 3
     reward := "the watch", art := ["fist"]},
    {name := "the pilot sells", seconds := 20, role := .teach, skill := "buy a knife", strain := 1
     reward := "a knife", art := ["knife"]},
    {name := "second duel", seconds := 15, role := .test, skill := "buy a knife", strain := 4
     reward := "the watch", art := ["knife"]}]

/-- The seconds until a sailor has nothing left, if every blow lands. -/
def timeOf (a : Attack) : Float := numbers.health.toFloat/a.amount*(a.windup + a.active + a.recovery)
def weak : Numbers := {numbers with health := 15}
def sailorOf (side : String) : Thing := person "sailor" side 0 0 1 []
def purses : List (Nat × Nat) :=
  (start numbers 1).things.toList.map fun t => (t.count "coin",t.count "knife")

/-- What the player gets from each row. No person has played yet, so each limit is a choice. -/
def aims : List (Brief.Aim Key) := [
  ⟨.goal,"One more duel always fits in.",[],[]⟩,
  ⟨.ship,"The deck is the whole world, and the sea is near.",[],[]⟩,
  ⟨.sailors,"Choose between fast and strong.",[],[]⟩,
  ⟨.trade,"Spend time on a knife, or use the time to hit.",[],[]⟩,
  ⟨.balance,"Both ways can win.",[],[]⟩,
  ⟨.start,"Learn one thing in each duel.",[],[]⟩,
  ⟨.device,"Everybody can play.",[],[]⟩]

def rows : List (Brief Key) := [
  ⟨.goal,"The last sailor on the deck gets the watch. A tie has no winner, and 20 seconds are the limit.",
    [``duel,``tempo,``hunt,``strikes],[
    .sample "each duel has an end" (seen.tapes.all (·.result.won.isSome) && duel.limit == 20),
    .sample "a duel lasts three to ten seconds"
      (seen.tapes.all fun t => 3 < t.result.seconds && t.result.seconds < 10),
    .sample "red can win against a boxer" (hunt.reach? found).isSome,
    .sample "two blows of one tick both count" ((game weak .boxer .boxer).play 7).won.isSome]⟩,
  ⟨.ship,"The ship swims, and the pilot steers it out of the harbor. Who falls into the sea swims slowly.",
    [``ship,``sea,``person,``pilot],[
    .sample "the ship swims with half of its hull"
      (2*ship.mass ≤ 10*4*2*sea.density && 10000 < ship.mass),
    .sample "the ship moves three meters in a duel"
      (seen.tapes.all fun t => (t.result.last.things[0]?).any fun s => 3 < s.at_.x),
    .sample "a sailor crosses the deck in less than four seconds and swims"
      ((sailorOf "").base "walk"*4 > 10 && (sailorOf "").base "swim" == 1)]⟩,
  ⟨.sailors,"Two sides with one sailor each. A punch is fast and weak, a stab is slow and strong.",
    [``punch,``stab,``person,``start,``sailor,``duel],[
    .sample "a stab wins sooner than a punch" (timeOf (stab numbers) < timeOf (punch numbers)),
    .sample "a stab shows itself longer before the hit"
      ((punch numbers).windup + 0.15 < (stab numbers).windup),
    .sample "a stab needs a knife and a punch needs nothing"
      ((stab numbers).needs == some "knife" && (punch numbers).needs.isNone),
    .sample "luck takes at most a quarter of the health"
      ((List.range 40).all fun k => (start numbers k).things.all fun t =>
        t.meters.all fun m => numbers.health.toFloat*3/4 ≤ m.2.value)]⟩,
  ⟨.trade,"The pilot has two knives. Each sailor has three coins, and nobody makes new ones.",
    [``start,``pilot,``numbers],[
    .sample "each sailor can pay for one knife, and the pilot has one for each"
      (purses == [(0,0),(0,2),(3,0),(3,0)] && numbers.price ≤ 3),
    .sample "a knife costs three coins" (!(seen.events "dealt").isEmpty &&
      (seen.events "dealt").all fun e => e.amount == if e.what == "coin" then 3 else 1)]⟩,
  ⟨.balance,"Buying and boxing can both win. Who does nothing never wins.",
    [``plans,``fair,``mirror,``knobs,``sailor],[
    .sample "no plan is always the best" plans.best.isEmpty,
    .sample "doing nothing loses" (plans.dead.map (·.1) == ["idle"]),
    .sample "two equal boxers win equally often" (fair.faults mirror).isEmpty,
    .sample "each number keeps an end at both of its limits"
      (Lab.stress knobs numbers fun n => ((game n .buyer .boxer).play 1).won.isSome).isEmpty]⟩,
  ⟨.start,"The first duel teaches the punch and the second one the knife.",[``flow,``aims],[
    .sample "the flow has no problem" flow.issues.isEmpty,
    .sample "the first lesson ends within half a minute"
      ((flow.beats.head?.map (·.seconds)).any (· ≤ 30)),
    .sample "every row has an aim" (aims.length == keys.length)]⟩,
  ⟨.device,"Four controls, three texts, four things.",
    [``controls,``words,``looks,``saved,``help,``seen],[
    .sample "every order has its own control" ((controls.map (·.1)).eraseDups.length == 4 &&
      controls.map (·.2) == ["go","punch","stab","offer"]),
    .sample "each text fits on its line" (words.all fun (t,n,_) => t.length ≤ n),
    .sample "each thing has a look" (seen.first.things.toList.map (·.name) == looks.map (·.1)),
    .sample "won duels stay" (saved.contains "won duels"),
    .sample "nobody needs a fast thumb or colors"
      (["hold to punch","stripes"].all fun h => help.any (·.1 == h)),
    .sample "only four things move" ((start numbers 1).things.size == looks.length)]⟩]

def paper : Brief.Game Key where
  keys
  rows
  root := ``rows
  game := [``duel]
  seen
  faults := duel.faults seen ++ tempo.faults seen ++ plans.faults ++ fair.faults mirror ++
    found.faults hunt
  shown :=
    let no := .no "The example has no such part."
    {screen := no, sound := no, figures := no, network := no, table := no, headset := no, story := no
     freeTalk := no, music := no, growth := no, money := no, levels := no, together := no
     collection := no}
  verbs := ["go","punch","stab","offer"]
  answers :=
    let all (key : Key) (titles : List String) := titles.map fun t => (t,[key])
    all .goal ["Start, end and what comes next","Order of events","Length and pace",
      "Ways to the goal and dead ends"] ++
    all .ship ["Places and ways","Bodies and their movement","Water and swimming","Vehicles"] ++
    all .sailors ["Harm and healing","Attacks and moves","Sides","Other orders"] ++
    all .trade ["Money and prices","Deals between two","Goods"] ++
    all .balance ["Worth of each choice","Win rate and difficulty","Computer players",
      "Careless players and tricks","Numbers to tune"] ++
    all .start ["Aims","Flow of play","First session"] ++
    all .device ["Controls","Saving and return","Names and texts","Look","Comfort and access",
      "Speed on the device"]
  excused := [("dead idle","Nobody should win without an act.")]

run_cmd guardWorldBrief paper
run_cmd guardBriefAims rows aims "1" keys
run_cmd guardBriefFlow aims .start flow
end Voyage
```

Try the check: write `ruder` for `rudder`, take the row of a topic out of `answers`, or give the knife 40 points. The messages name the problem.

# What the check finds
%%%
tag := "brief-finds"
%%%

:::table +header
*
  * Problem
  * Example of the message
*
  * A word that no rule reads
  * `no rule reads the stat ruder. Did you mean 'rudder'? (key: stat ruder)`
*
  * A rule, a thing, a place or a good without use
  * `nothing ever happens with 'boat' (key: thing boat)`
*
  * A game without an end
  * `no game comes to its end (key: game end)`
*
  * A topic without a row
  * `topic 'Vehicles' has no row, but the game uses the stat seats.`
*
  * A row without data of its topic
  * `topic 'Goods' says nothing about 'rope'. Link a definition that holds it`
*
  * A sample that no change breaks
  * `sample 'a ship' passed after 58 changes of the design`
:::

Join the lists of all checks that fit your game in the field `faults`. {ref "world-check"}[Check a game] has examples.

:::table +header
*
  * Question
  * Check
*
  * Can somebody get stuck, or make goods without end?
  * {name Gamelib.World.Check.Search}`Search`, {name Gamelib.World.Check.Found.faults}`Found.faults`
*
  * Is the game too long, too short, too quiet or too crowded?
  * {name Gamelib.World.Check.Pace.faults}`Pace.faults`
*
  * Is a choice always the best, or never worth it?
  * {name Gamelib.World.Check.Rates.faults}`Rates.faults`
*
  * Does skill count? Does the difficulty rise in small steps? Does a target hold?
  * {name Gamelib.World.Check.Rates.climbs}`Rates.climbs`, {name Gamelib.World.Check.Rates.steps}`Rates.steps`, {name Gamelib.World.Check.Rates.inside}`Rates.inside`
*
  * Are the sides equal, and does an early lead decide the game?
  * {name Gamelib.World.Check.Fair.faults}`Fair.faults`
*
  * Which cards, attacks or recipes does nobody take?
  * {name Gamelib.World.Check.Habit.faults}`Habit.faults`
*
  * Does a combo or a turn go on without end?
  * {name Gamelib.World.Check.Chains.faults}`Chains.faults`
*
  * Who waits too long, or is out for too long?
  * {name Gamelib.World.Check.Seats.faults}`Seats.faults`
*
  * Does money flood the world?
  * {name Gamelib.World.Check.Seen.floods}`Seen.floods`
*
  * Does the player get each event, warning, key, number and text?
  * {name Gamelib.World.Check.Views.faults}`Views.faults`
:::

# Parts outside of the world
%%%
tag := "brief-shown"
%%%

`shown` has one field for each part that the world does not hold. Write `.yes`, or `.no` with a reason. A part with `.yes` adds topics, and some of them ask for a table.

:::table +header
*
  * Part
  * The rows must link
*
  * `screen`
  * The controls ({name Gamelib.World.Show.Scheme}`Scheme`), the texts ({name Gamelib.World.Show.Texts}`Texts`), the camera ({name Gamelib.World.Show.Camera}`Camera`), the pages ({name Gamelib.World.Show.Leaf}`Leaf`) and the cues ({name Gamelib.World.Show.Row}`Row`)
*
  * `sound`
  * The cues ({name Gamelib.World.Show.Row}`Row`)
*
  * `figures`
  * The clips ({name Gamelib.World.Show.Clip}`Clip`)
*
  * `music`
  * The charts ({name Gamelib.World.Show.Chart}`Chart`)
*
  * `story`
  * A search that reaches the endings ({name Gamelib.World.Check.Search}`Search`)
*
  * `freeTalk`
  * The scenes for readers
*
  * `levels`
  * A trial for each level ({name Gamelib.World.Check.Rates}`Rates`)
*
  * `together`
  * The waiting times or the equal sides ({name Gamelib.World.Check.Seats}`Seats`, {name Gamelib.World.Check.Fair}`Fair`)
*
  * `money`
  * The chances or the prices ({name Gamelib.Lab.Banner}`Banner`, {name Gamelib.Lab.Prize}`Prize`)
:::

The checks read words, links and numbers. They do not read the meaning of a sentence, and they do not tell whether the game is fun. "Never" means: never in the runs that you played. So use several seeds and computer players with different habits.
