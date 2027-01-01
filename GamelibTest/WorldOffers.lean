import Gamelib.Core.FirstHit.Streak
import Gamelib.World
import Gamelib.World.Rules.PeopleCheck
import Gamelib.World.Rules.PeopleOffers
import Gamelib.World.Rules.PeopleTalk

/-! Tests of ways to a goal, the worth of offers, draws with a guarantee, lines that repeat, and prices over time. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People Gamelib.World.Check

/-! ## Goals and offers -/

private def saw : Bargain := {name := "saw",price := [("log",1)],gives := [("plank",4)],seconds := 10}
private def build : Bargain := {name := "build",price := [("plank",6),("nail",3)],gives := [("chair",1)],seconds := 60}
private def offers : List Bargain := [saw,build,{name := "smith",price := [("iron",1)],gives := [("nail",10)]}]
#guard missing [("coin",3),("rope",2)] [("coin",5),("rope",1),("map",1)] == [("coin",2),("map",1)]
-- Two planks are left from the first chair, and six nails, so the second chair needs less. The goods in the bag count.
#guard let w := wayTo offers [] [("chair",2)]; w.raw == [("log",3),("iron",1)] && w.uses == [("saw",3),("smith",1),("build",2)] && w.seconds == 150 && w.loop.isNone
#guard (wayTo offers [("plank",5),("nail",3)] [("chair",1)]).raw == [("log",1)] && (wayTo offers [("chair",1)] [("chair",1)]).uses.isEmpty
#guard (wayTo [{name := "a",price := [("y",1)],gives := [("x",1)]},{name := "b",price := [("x",1)],gives := [("y",1)]}] [] [("x",1)]).loop == some "x"
private def raw : List (String × Float) := [("coin",1),("log",8),("iron",10)]
private def shop (n : Nat) : Bargain := {name := "shop",price := [("coin",n)],gives := [("chair",1)]}
-- A chair costs 12 for planks and 3 for nails. A shop is worth the difference, and a dear one is worth nothing.
#guard (worthsOf offers raw).lookup "chair" == some 15 && (shop 11).saves (shop 11 :: offers) raw == some 4 && (shop 20).saves (shop 20 :: offers) raw == some (-5)
#guard (shop 20).saves (shop 20 :: offers) raw (wage := 0.5) == some 32.5
#guard (offers.headD default).saves offers raw == none && (worthsOf offers [("log",8)]).lookup "chair" == none

/-! ## Draws -/

private def gold : Pull := {name := "gold",chance := 20,from_ := 9,grows := 200,sure := 12,price := [("coin",1)],wins := [("star",1)],else_ := [("dust",1)]}
-- The same numbers as the general schedule of the library.
private def tables : List (Distribution Bool) := (List.range 11).map fun k => (Distribution.ofEntries? [(true,gold.odds k),(false,1000-gold.odds k)]).getD (.certain true)
#guard [(5,1,0),(14,2,0),(13,1,4),(6,1,8),(3,0,0)].all fun (draws,wins,missed) => gold.chanceBy draws wins missed == FirstHit.Streak.chance id tables missed draws wins
#guard gold.chanceBy 1 == 1/50 && gold.chanceBy 11 < 1 && gold.chanceBy 12 == 1 && gold.chanceBy 1 1 11 == 1 && gold.chanceBy 11 1 1 == 1 && gold.chanceBy 2 3 == 0
#guard gold.drawsFor (1/2) == some 12 && ({gold with sure := 1000,from_ := 1000,chance := 20} : Pull).drawsFor (1/2) == some 35 && ({gold with sure := 1} : Pull).mean == 1
private def long : Rat := ({gold with sure := 90,from_ := 73,grows := 60,chance := 6} : Pull).chanceBy 180 3
#guard 41/100 < long && long < 412/1000
-- The rule draws from the same data. 20000 coins give the exact mean of 10.6 draws for one star, and nobody draws without a coin.
private def player (coins : Nat) : World := {things := #[{name := "p",goods := [("coin",coins)]}]}
private def each : Rule Unit := .of "each" fun _ => #[.order {who := 0,verb := "pull",what := "gold"}]
private def purse (coins ticks : Nat) : Bill := ((World.run (each ++ pulls [gold]) (player coins) ticks).things.getD 0 default).goods
#guard let b := purse 20000 20100; let stars := (b.lookup "star").getD 0; stars + (b.lookup "dust").getD 0 == 20000 && !b.any (·.1 == "coin") && 1800 < stars && stars < 1970 &&
  106/10 - gold.mean < 1/100 && gold.mean - 106/10 < 1/100
#guard 2 ≤ ((purse 24 40).lookup "star").getD 0

/-! ## Lines on a tape -/

private def hall (names : List String) : World := {tick := 0.5,things := names.toArray.map fun n => {name := n,kind := "person"}}
private def say (texts : List String) (rest : Float) : List Line := texts.map fun t => {text := t,who := Ask.any,rest,often := 0.5}
private def tape (texts : List String) (rest seconds : Float) (names : List String := ["a"]) : Tape :=
  ({rules := chatter (say texts rest) 1 15 5,start := fun _ => hall names,limit := seconds} : Game _).watch {} 1
#guard let l := lineFaults [tape ["Hello.","Rain."] 10 300] ["Hello.","Rain.","Snow."] 60; l.length == 3 && l.contains "line Snow.: never comes" &&
  (l.headD "").startsWith "line Hello.: comes again too soon"
#guard (tape ["Hello.","Rain."] 100 300 |> fun t => lineFaults [t] ["Hello.","Rain."] 60) == [] && lineFaults [tape ["Hello.","Rain."] 10 300] ["Hello.","Rain."] 60 (most := 1000) == []
-- After a few seconds the player has heard all.
#guard let t := tape ["Hello.","Rain."] 100 300; (heardAll? t ["Hello.","Rain."]).any (· < 30) && (lineFaults [t] ["Hello.","Rain."] 60 (fresh := 120)).length == 1 && heardAll? t ["Snow."] == none
-- Each speaker rests, but a player who hears two of them hears the same line twice. Somebody who hears only one of them does not.
#guard let t := tape ["Hello."] 200 150 ["a","b"]; (lineFaults [t] ["Hello."] 60).length == 1 && lineFaults [t] ["Hello."] 60 (hears := fun e => e.kind == "line" && e.who == some 0) == []

/-! ## Prices over time -/

/-- Somebody buys a rope each five seconds. Each sale raises the price, and `back` brings it down again. -/
private def buyer : Rule Unit := .of "buyer" fun w => if w.steps % 10 == 3 then #[.order {who := 1,verb := "buy",target := some 0,what := "rope",amount := 1}] else #[]
private def stand : World := {tick := 0.5,things := #[{name := "stall",goods := [("rope",1000)],stats := [("price:rope",10)],meters := [("price:rope",⟨10,1000,0⟩)]},
  {name := "p",goods := [("coin",100000)]}]}
private def stall (back : Float) := ({rules := shops (step := 0.02) (back := back) (every := 5) ++ buyer,start := fun _ => stand,limit := 300} : Game _)
private def price (back : Float) := courseOf (stall back) 1 5 (priceOf "stall" "rope")
#guard (price 0).size == 61 && (growth? (price 0)).any (2 < ·) && (growth? (price 0.5)).any fun x => 0.95 < x && x < 1.1
#guard (priceFaults [("rope",price 0),("cord",price 0.5)]).length == 1 && priceFaults [("silk",#[])] == ["price silk: none at the start"] && (priceFaults [("x",#[8,8,1,1])]).length == 1
#guard basket [price 0.5,price 0.5] < 110 && 200 < basket [price 0]
-- No coin comes from nowhere.
#guard let c := courseOf (stall 0) 1 50 (stockOf "coin"); c.all (· == 100000)
#guard salesOf ((stall 0).watch {} 1) "rope" == 0 && salesOf {result := default,events := #[(3,{kind := "sold",what := "rope",amount := 2}),(9,
  {kind := "sold",what := "rope"})]} "rope" 0 5 (·.amount) == 2

/-! ## Groups without a role -/

-- Here a team needs one guard, and a second archer is a little better than a bard.
#guard lackingOf (fun t k => t.contains "guard" && k % 10 < 6 + t.count "archer") ["guard","archer","archer","bard"] 10 == [("",8),("guard",0),("archer",6),("bard",9)]
