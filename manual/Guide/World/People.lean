import VersoManual
import Gamelib.World
import Gamelib.World.Rules.PeopleCheck
import Gamelib.World.Rules.PeopleDays
import Gamelib.World.Rules.PeopleGroups
import Gamelib.World.Rules.PeopleMarket
import Gamelib.World.Rules.PeopleOffers
import Gamelib.World.Rules.PeopleWork

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add people, towns and nations" =>
%%%
tag := "world-people"
%%%

These rules give people days, needs, work, trade, groups and talk. A group, a market or a nation is a thing without a body, so it can hold goods and ties like a person. Put the blocks of this chapter into one file.

# Give the days a plan
%%%
tag := "people-days"
%%%

{name Gamelib.World.Rules.People.Calendar}`Calendar` names the hours, days and seasons. {name Gamelib.World.Rules.People.routines}`routines` sends people to places by the hour. They still walk there, so a wall or a fight can stop them.

Import `Gamelib.World`, `Gamelib.World.Rules.PeopleDays`, `Gamelib.World.Rules.PeopleGroups`, `Gamelib.World.Rules.PeopleMarket`, `Gamelib.World.Rules.PeopleWork`.

```lean
namespace Town
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People
open Blockout (Vec)

def person (name : String) (at_ : Vec := {}) (goods : List (String × Nat) := []) : Thing where
  name
  goods
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_}
  stats := [("walk",5)]
  meters := [("health",⟨100,100,0⟩)]
def block (name : String) (at_ size : Vec) : Thing := {
  name, frame := {at_}, parts := #[{shape := .box size}]}
def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick).toArray.map fun (_,o) => .order o
def get (w : World) (i : Id) : Thing := w.things.getD i {name := ""}

def year (start : Float) : Calendar where
  start := start
  phases := [("day",6),("night",20)]
  almanac := {seasons := [{name := "warm", days := 30, sky := [("sun",1)]}]}
def plan : List Visit := [
  {when_ := Ask.hours 20 6, spot := .to "home"}, {when_ := Ask.any, spot := .near "table"}]
def street : World := {things := #[
  block "floor" ⟨0,0,-0.5⟩ ⟨200,200,1⟩, {name := "clock", kind := "clock", stats := [("day",240)]},
  {person "ann" ⟨0,0,1⟩ with stats := [("walk",5),("routine",1)], ties := [(3,"home",1)]},
  block "house" ⟨10,0,0.5⟩ ⟨1,1,1⟩, {block "table" ⟨-10,0,0.5⟩ ⟨1,1,1⟩ with stats := [("table",1)]}]}
def after_ (hour : Float) := run (walk ++ calendar (year hour) ++ routines "plain" 1 plan) street 160
-- By day Ann goes to the table, and at night she goes home.
#guard (get (after_ 8) 2).at_.x < -7 && (get (after_ 21) 2).at_.x > 7
```

# Let people work
%%%
tag := "people-work"
%%%

{name Gamelib.World.Rules.People.Task}`Task` is work with a place, a time, goods and a payment. {name Gamelib.World.Rules.People.workers}`workers` is the computer player. It chooses work by the needs of the worker.

Continue in the same file.

```lean
def bake : Task := {
  name := "bake", seconds := 4, place := "oven", uses := [("flour",2)], yields := [("bread",1)]
  pays := [("coin",3)]}
def eat : Task := {name := "eat", seconds := 1, takes := [("bread",1)], fills := [("food",40)]}
def bakery (food : Float) : World := {tick := 0.5, gravity := 0, things := #[
  {block "oven" {} ⟨1,1,1⟩ with stats := [("oven",1)], goods := [("flour",10),("coin",50)]},
  {person "ann" ⟨1,0,0⟩ [("bread",1)] with
    stats := [("worker",1)], meters := [("food",⟨food,100,0⟩)]}]}
def shift (food : Float) := run (workers [bake,eat] ++ tasks [bake,eat]) (bakery food) 16
-- Ann eats when she is hungry. Otherwise she bakes and earns coins.
#guard (get (shift 10) 1).level "food" ≥ 50
#guard (get (shift 90) 1).count "bread" == 1 && (get (shift 90) 1).count "coin" ≥ 3
```

# Buy and sell
%%%
tag := "people-market"
%%%

{name Gamelib.World.Rules.People.shops}`shops` sells at the prices of a shop, and a price can rise with each sale. {name Gamelib.World.Rules.People.markets}`markets` and {name Gamelib.World.Rules.People.auctions}`auctions` let people set the prices. {name Gamelib.World.Rules.trade}`trade` is for two people without a shop.

Continue in the same file.

```lean
def shop : Thing := {block "shop" {} ⟨1,1,1⟩ with
  stats := [("price:rope",4)], goods := [("rope",5),("coin",9)]
  meters := [("price:rope",⟨4,1000,0⟩)]}
def buy (amount : Float) (coins : Nat := 20) : World := run
  (shops (step := 0.1) ++ script [(0,{who := 1, verb := "buy", target := some 0, what := "rope", amount})])
  {tick := 1, gravity := 0, things := #[shop, person "ann" ⟨1,0,0⟩ [("coin",coins)]]} 3
#guard (get (buy 2) 1).count "rope" == 2 && (get (buy 2) 1).count "coin" < 20
#guard (get (buy 2) 0).level "price:rope" > 4.5
-- Without enough coins nothing changes.
#guard (get (buy 2 7) 1).goods == [("coin",7)]
```

# Found groups and make treaties
%%%
tag := "people-groups"
%%%

{name Gamelib.World.Rules.People.groups}`groups` founds guilds and nations and keeps the rank of each member. {name Gamelib.World.Rules.People.pacts}`pacts` makes treaties between people or groups. {name Gamelib.World.Rules.People.treaties}`treaties` holds usual ones, such as peace, war and trade. The fights ask the same ties, so a peace stops them.

Continue in the same file.

```lean
def sign (l : List (Float × Id × String × Id × String)) : World :=
  run (script (l.map fun (t,who,verb,to,what) => (t,{who, verb, what, target := some to})) ++
      pacts treaties)
    {tick := 1, gravity := 0, things := #[{name := "red", kind := "state"}, {name := "blue", kind := "state"},
      {person "ann" with side := "red"}, {person "bo" with side := "blue"}]} 9
#guard (sign []).hostile 2 3
#guard !(sign [(0,0,"propose",1,"peace"),(2,1,"consent",0,"peace")]).hostile 2 3
-- Both must want the peace.
#guard (sign [(0,0,"propose",1,"peace")]).hostile 2 3
end Town
```

# Check prices and draws
%%%
tag := "people-offers"
%%%

An offer is anything that takes goods and gives goods, such as a shop, a recipe or a job. {name Gamelib.World.Rules.People.wayTo}`wayTo` lists what a player needs for a goal, and {name Gamelib.World.Rules.People.Bargain.saves}`Bargain.saves` tells whether an offer is worth its price. A {name Gamelib.World.Rules.People.Pull}`Pull` is a draw by chance with a guarantee.

Import `Gamelib.World.Rules.PeopleCheck`, `Gamelib.World.Rules.PeopleOffers`.

```lean
namespace Offers
open Gamelib Gamelib.World Gamelib.World.Rules.People

def saw : Bargain := {name := "saw", price := [("log",1)], gives := [("plank",4)], seconds := 10}
def build : Bargain := {
  name := "build", price := [("plank",6),("nail",3)], gives := [("chair",1)], seconds := 60}
def smith : Bargain := {name := "smith", price := [("iron",1)], gives := [("nail",10)]}
def offers : List Bargain := [saw,build,smith]
#guard (wayTo offers [] [("chair",2)]).raw == [("log",3),("iron",1)]
#guard (wayTo offers [] [("chair",2)]).seconds == 150

/-- What a log and a piece of iron cost in coins. -/
def raw : List (String × Float) := [("coin",1),("log",8),("iron",10)]
def shop (price : Nat) : Bargain := {name := "shop", price := [("coin",price)], gives := [("chair",1)]}
-- A chair costs 15 coins to make. A shop that asks for 20 is a bad offer.
#guard (shop 11).saves (shop 11 :: offers) raw == some 4
#guard (shop 20).saves (shop 20 :: offers) raw == some (-5)

/-- A star has a chance of 2 percent. After nine misses it grows, and the twelfth draw is sure. -/
def gold : Pull := {
  name := "gold", chance := 20, from_ := 9, grows := 200, sure := 12
  price := [("coin",1)], wins := [("star",1)]}
#guard gold.chanceBy 1 == 1/50
#guard gold.chanceBy 11 < 1 && gold.chanceBy 12 == 1

-- The price of bread stays the same, and the price of gems grows too much.
#guard (priceFaults [("bread",#[5,5,5,5]),("gem",#[5,10,20,40])]).length == 1
end Offers
```

The rule {name Gamelib.World.Rules.People.pulls}`pulls` draws from the same data in a game. {name Gamelib.World.Rules.People.courseOf}`courseOf` plays a game and records a price for {name Gamelib.World.Rules.People.priceFaults}`priceFaults`. {name Gamelib.World.Rules.People.lineFaults}`lineFaults` finds lines of speech that come again too soon or never. {name Gamelib.World.Rules.People.lackingOf}`lackingOf` tests whether a group wins without one of its roles.
