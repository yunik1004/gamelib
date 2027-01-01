import VersoManual
import Guide.World.Fights
import Guide.World.Vehicles
import Guide.World.Matter
import Guide.World.Turns
import Guide.World.People
import Guide.World.Contests
import Guide.World.Maps
import Guide.World.Show
import Guide.World.Checks
import Gamelib.World
import Gamelib.World.Check.Pace

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Build a game from rules" =>
%%%
tag := "world"
%%%

A game is one {name Gamelib.World}`World` and a list of rules. The world holds tables: things, areas, orders and events. A thing can be a person, a wall, a ship, a guild or a card.
Each rule reads the tables and returns the changes that it wants. The world carries out the changes of all rules together.
So rules never call each other. A new rule needs no change in another module, and people can walk, fight and trade on a ship that no rule for people knows.

This chapter builds one small game. Put all blocks into one file. The next chapters show the rules of each subject.

* {ref "world-fights"}[Fights], {ref "world-vehicles"}[vehicles], {ref "world-matter"}[things to use and build], {ref "world-turns"}[turns, skills and cards], {ref "world-people"}[people, towns and nations], {ref "world-contests"}[contests and sports].
* {ref "world-maps"}[Houses and maps], with their ways, runs and proofs.
* {ref "world-show"}[Controls, sounds and screens] for the player, and {ref "world-check"}[checks] for you.

# Put people on land
%%%
tag := "world-start"
%%%

Write the content as things. Lengths are meters, masses are kilograms and times are seconds. `stats` are numbers of the kind, such as the speed of a walk. `meters` are amounts with limits, such as health. Goods are counted.
The rule {name Gamelib.World.Rules.walk}`walk` carries out the orders `go` and `jump` of everything with legs.

Import `Gamelib.World`, `Gamelib.World.Check.Pace`.

```lean
namespace Harbor
open Gamelib Gamelib.World Gamelib.World.Rules
open Blockout (Vec)

def person (name side : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  side
  goods
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_}
  stats := [("walk",4),("jump",5),("swim",1)]
  meters := [("health",⟨30,30,0⟩)]

def quay : Thing where
  name := "quay"
  frame := {at_ := ⟨-10,0,0.5⟩}
  parts := #[{shape := .box ⟨10,20,2⟩}]

/-- Somebody gives the same order in each tick. -/
def hold (who : Id) (verb : String) (aim : Vec) : Rule Unit :=
  .of s!"hold {who} {verb}" fun _ => #[.order {who, verb, aim}]

def place (w : World) (name : String) : Vec :=
  (((w.find? name).bind w.thing?).map (·.at_)).getD {}

def land : World := {things := #[quay, person "ann" "crew" ⟨-9,0,2.6⟩]}
def east : Vec := ⟨1,0,0⟩

-- A second has 40 ticks. Ann walks three meters and stays on the quay.
def walked := run (walk ++ hold 1 "go" east) land 30
#guard (place walked "ann").x > -6.5 && (place walked "ann").z > 2.4
-- Without the rule `walk` the order does nothing.
#guard (place (run (hold 1 "go" east) land 30) "ann").x < -8.9
```

# Add water and a ship
%%%
tag := "world-ship"
%%%

An area of the kind `water` has a density. The rule {name Gamelib.World.Rules.fluid}`fluid` lifts each body in it. A ship is a thing with a body, a mass and an engine. {name Gamelib.World.Rules.ride}`ride` carries out `board` and `leave`, and the orders of the rider then steer the ship.
Nothing changes for Ann. She stands on the deck because the deck is a body like the quay.

Continue in the same file.

```lean
def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0.2,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]

def sea : Area where
  name := "sea"
  kind := "water"
  at_ := ⟨0,0,-20⟩
  size := ⟨400,400,40⟩
  density := 1000
  drag := 0.3

def harbor : World := {areas := #[sea], things := #[
  quay, ship, person "ann" "crew" ⟨-3,0,2.6⟩, person "bo" "thieves" ⟨2,0,2.6⟩,
  person "cy" "" ⟨-4,1,2.6⟩ [("rope",2)]]}

def sail := walk ++ fluid ++ ride
def board : Rule Unit := .of "board" fun w =>
  if w.steps == 1 then #[.order {who := 2, verb := "board", target := some 1}] else #[]

-- Ann steers out of the harbor. Cy gives no order and moves along with the deck.
def left := run (sail ++ board ++ hold 2 "go" east) harbor 200
#guard (place left "ship").x > 2
#guard ((place left "cy").x - (place left "ship").x + 4.2).abs < 0.2
```

# Add a fight and trade
%%%
tag := "world-fight"
%%%

An attack is data. {name Gamelib.World.Rules.strikes}`strikes` turns the order `punch` into hits, and {name Gamelib.World.Rules.mortal}`mortal` removes a body without health.
{name Gamelib.World.Rules.trade}`trade` carries out offers between any two things that hold goods. Both rules work on the deck without a word about ships.

Continue in the same file.

```lean
open Gamelib.World.Rules.Fight (Attack)

def punch : Attack := {verb := "punch", amount := 10, reach := 1.2}
def rules := sail ++ strikes [punch] ++ trade ++ mortal

/-- Bo walks to Ann and strikes. -/
def thief : Rule Unit := .of "thief" fun w =>
  match w.find? "bo", w.find? "ann" with
  | some bo, some ann =>
    let way := place w "ann" - place w "bo"
    #[.order {who := bo, verb := if way.length < 1.5 then "punch" else "go", aim := way, target := some ann}]
  | _, _ => #[]

def fight := record (rules ++ thief) harbor 100

-- Ann has 30 health and does not strike back. Bo needs three blows.
#guard (fight.2.filter (·.2.kind == "hit")).size == 3
#guard (fight.1.find? "ann").isNone && (fight.1.find? "bo").isSome

def deal : Rule Unit := .of "deal" fun w =>
  if w.steps == 1 then
    #[.order {who := 4, verb := "offer", target := some 2, what := "1 rope for 0 coin"}]
  else if w.steps == 3 then
    #[.order {who := 2, verb := "accept", target := some 4}] else #[]
```

{name Gamelib.World.record}`record` keeps the events with their times. Sounds, warnings and goals read the same events.

# Write a rule of your own
%%%
tag := "world-rule"
%%%

Write a rule when no module has it. {name Gamelib.World.Rule.each}`Rule.each` asks for a name, for the things that take part and for their changes. Here cold water takes health, and everybody knows how to get out.
The rule reads areas and does not ask where the water comes from. So it also works for a lake, a flood or a leak in a hull.

Continue in the same file.

```lean
def cold (loss : Float) : Rule Unit := .each "cold" (·.kind == "person") fun w i t =>
  if (w.areasAt "water" t.at_).isEmpty then #[]
  else #[.fill i "health" (-loss*w.tick*w.pace i)]

def health (w : World) (name : String) : Float :=
  (((w.find? name).bind w.thing?).map (·.level "health")).getD 0
def swim : World := {areas := #[sea], things := #[person "dee" "crew" ⟨30,0,-1⟩, quay]}

-- Dee loses health until the water lifts the middle of her body above the surface.
-- Nobody loses health on land.
#guard health (run (rules ++ cold 2) swim 40) "dee" < 29.5
#guard health (run (rules ++ cold 2) land 40) "ann" == 30
-- The list of the rules can have any order. Each rule needs its own name.
#guard (run (rules ++ cold 2) swim 40).things == (run (cold 2 ++ rules) swim 40).things
#guard (rules ++ cold 2).doubles swim == [] && (walk ++ walk).doubles land == ["walk"]
```

{name Gamelib.World.Rule.gather_perm}`Rule.gather_perm` proves that the order makes no difference if all names differ. Keep a memory with {name Gamelib.World.Rule.keep}`Rule.keep` only for what no other rule needs. What others may read belongs into the world.

# Add computer players and compare them
%%%
tag := "world-play"
%%%

A computer player is a rule that gives orders, as a person does. {name Gamelib.World.Check.Game}`Check.Game` adds a start for each seed, a time limit and an end. Then one call plays many games.

Continue in the same file.

```lean
open Gamelib.World.Check

inductive Plan where | idle | box | late deriving Repr, BEq, Inhabited

/-- Ann does nothing, strikes back at once, or waits until the first blow. -/
def guard_ (plan : Plan) : Rule Unit := .of "guard" fun w =>
  match w.find? "ann" with
  | some ann =>
    let way := place w "bo" - place w "ann"
    let hurt := health w "ann" < 30
    if plan == .idle || plan == .late && !hurt then #[] else
      #[.order {who := ann, verb := if way.length < 1.5 then "punch" else "go", aim := way}]
  | none => #[]

def duel (plan : Plan) := ({
  rules := rules ++ cold 2 ++ thief ++ guard_ plan
  -- The seed decides how strong the thief is.
  start seed := {harbor with things := harbor.things.modify 3 fun t =>
    let most := 10 + (seed % 30).toFloat
    {t with meters := [("health",⟨most,most,0⟩)]}}
  limit := 10
  sides := ["crew","thieves"]
  over w :=
    let left := ["crew","thieves"].filter fun s => w.all.any fun (_,t) => t.side == s
    if left.length == 2 then none else some left} : Game _)

-- Ann cannot win without an act. To wait for the first blow is as good as to start.
#guard !((duel .idle).wins "crew" 1)
#guard [Plan.idle, .late, .box].map (fun p =>
  (List.range 20).countP ((duel p).wins "crew")) == [0,11,11]
end Harbor
```

To find out more than wins, use the {ref "world-check"}[checks of a game].

{include 1 Guide.World.Fights}

{include 1 Guide.World.Vehicles}

{include 1 Guide.World.Matter}

{include 1 Guide.World.Turns}

{include 1 Guide.World.People}

{include 1 Guide.World.Contests}

{include 1 Guide.World.Maps}

{include 1 Guide.World.Show}

{include 1 Guide.World.Checks}
