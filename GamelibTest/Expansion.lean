import Gamelib.Simulation.Expansion
import Gamelib.Verification.Balance.Plans

namespace GamelibTest.Expansion
open Gamelib Gamelib.Expansion

/-! ## An idle game: one currency, prices that rise, and upgrades that double -/

def bakery : Expansion where
  items := ["crumb"]
  hand := [(0,1)]
  offers := #[{name := "mouse",price := rising 0 10 15,gives := [(0,1)],every := 5},{name := "oven",price := rising 0 200 15,gives := [(0,8)],every := 5},
    {name := "whistle",price := fun _ => [(0,150)],needs := [(0,5)],most := some 1,lifts := [(0,2,1)]},{name := "statue",price := fun _ => [(0,400)],most := some 1},{name := "gold cat",price := fun _ => [(0,20000)],most := some 1}]
def cat (s : Now bakery) : Bool := 0 < s.units 4
def clever : Rule bakery := .first [fun _ => some 4,.payback [0,1,2,3]]
def hoarder : Rule bakery := fun _ => some 4
#guard bakery.closed == [] && rising 0 100 10 2 == [(0,121)]
-- The first purchase needs ten crumbs. The mouse gives its first crumb five ticks later. A mouse of tick 11 waits for the next cycle.
#guard let s := bakery.run (.follow [0]) 15; s.log == [(10,0)] && s.stock 0 == 6 && (bakery.run (.follow [0]) 20).stock 0 == 12 && (bakery.run (fun s => if s.now == 11 then some 0 else none) 19).stock 0 == 9
#guard (bakery.run clever 6000 cat).now*4 ≤ (bakery.run hoarder 30000 cat).now
-- Nobody who counts the payback buys a statue, and the whistle comes before most of the mice.
#guard (bakery.run clever 6000 cat).never == [3] && ((bakery.run clever 6000 cat).when? 2).any (· < 600)
def firstWish (r : Rule bakery) : Option Nat := r bakery.begin_
#guard firstWish (.payback [3]) == none && firstWish (.cheapest [0,1]) == some 0 && firstWish (.cheapest [2]) == none

/-! ## A farm: seasons, seeds with a life, fields, sales and one barn -/

def day : Nat := 1
def spring (t : Nat) : Bool := t%56 < 28
def farm : Expansion where
  items := ["coin","turnip","milk"]
  start := [(0,30)]
  room := some 20
  offers := #[{name := "turnip seed",price := fun _ => [(0,5)],gives := [(1,1)],every := 4,life := some 1,sold := spring,works := spring,room := 1},
    {name := "bean seed",price := fun _ => [(0,12)],gives := [(1,1)],every := 6,life := some 3,sold := spring,works := spring,room := 1},
    {name := "sell a turnip",price := fun _ => [(1,1)],grants := [(0,9)]},{name := "barn",price := fun _ => [(0,120)],most := some 1,room := 6},
    {name := "cow",price := fun n => [(0,80+20*n)],needs := [(3,1)],gives := [(2,1)],takes := [(1,1)],every := 2,most := some 2}]
def farmer : Rule farm := .first [fun s => if 0 < s.stock 1 && s.units 4*3 < s.stock 1 then some 2 else none,.upTo [(3,1)] |> .keeping 0 60,.upTo [(4,1)] |> .keeping 0 40,.upTo [(0,14)]]
#guard farm.closed == []
#guard let s := farm.run farmer 28; s.units 3 == 1 && s.units 4 == 1 && s.longestWait ≤ 6 && farm.used s ≤ 20
-- All plants are gone in the first days of summer, and the shop sells no seeds then.
#guard let s := farm.run farmer 30; s.units 0 == 0 && s.batches.isEmpty && !farm.isOpen s 0
-- One bean plant gives three times and dies.
#guard let s := farm.run (.follow [1]) 20; s.stock 1 == 3 && s.units 1 == 0 && (farm.run (.follow [1]) 17).stock 1 == 2
-- A seed on day 25 is lost, because it needs four days.
#guard let s := farm.run (fun s => if s.now == 25 && s.log.isEmpty then some 0 else none) 40; s.log == [(25,0)] && s.stock 1 == 0 && s.units 0 == 0
-- A cow without turnips gives no milk, and with one turnip it gives one.
#guard let s : Now farm := {farm.begin_ with owned := #[0,0,0,1,1],awake := #[0,0,0,1,1]}; (farm.play (fun _ => none) (fun _ => false) 9 s 6).stock 2 == 0 && (farm.play (fun _ => none) (fun _ => false) 9 {s with depot := s.depot.add 0 1} 6).stock 2 == 1

/-! ## Limits of the shop -/

def shopOf (o : Offer) (room : Option Nat := none) : Expansion := {items := ["coin"],offers := #[o],start := [(0,100)],room}
def bought (o : Offer) (room : Option Nat := none) : Nat := ((shopOf o room).run (.follow (List.replicate 9 0)) 9).log.length
#guard bought {name := "a",price := fun _ => [(0,30)]} == 3 && bought {name := "a",price := fun _ => [(0,1)],most := some 2} == 2 && bought {name := "a",price := fun _ => [(0,1)],room := 3} (some 7) == 2
#guard bought {name := "a",price := fun _ => [(0,1)],busy := 4} == 3 && bought {name := "a",price := fun _ => [(0,1)],needs := [(0,1)]} == 0
#guard (shopOf {name := "a",price := fun _ => [(0,1)],needs := [(0,1)]}).closed == [0] && (shopOf {name := "a",price := fun _ => [],needs := [(7,1)]}).closed == [0]
-- Two technologies that need each other, and a price in an item that nobody makes.
#guard ({items := ["coin","gem"],start := [(0,9)],offers := #[{name := "a",price := fun _ => [],needs := [(1,1)]},{name := "b",price := fun _ => [],needs := [(0,1)]},{name := "c",price := fun _ => [(1,1)]},{name := "d",price := fun _ => [(0,1)]}]} : Expansion).closed == [0,1,2]
#guard ((shopOf {name := "a",price := fun _ => [(0,30)]}).run (.follow [0]) 9).waits == [0,9]
example (s : Now farm) : s.stock 0 + s.depot.used.getD 0 0 = s.depot.made.getD 0 0 := farm.nothing_lost s (by decide)
-- A search for a build order can only improve the order that it starts from.
def ovens (plan : List Nat) : Nat := bakery.ticksFor (.follow plan) (fun s => 3 ≤ s.units 1) 1000
def plans : Lab.PlanSpace Nat := {choices := #[0,1,2],most := 12}
#guard (plans.climb (fun l => (ovens l : Rat)) 6 8 [0,0,1,1,1] (.ofSeed 0)).2 < ovens [0,0,1,1,1]
#guard ovens [0] == 1001
end GamelibTest.Expansion
