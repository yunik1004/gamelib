import Gamelib.Simulation.RecipeBook

namespace GamelibTest.RecipeBook
open Gamelib

/-! An oil works with two outputs and a loop, and a kitchen. -/

-- Items: 0 crude, 1 heavy, 2 light, 3 water, 4 plastic.
def oil : RecipeBook Nat := #[{name := "well",gives := [(0,10)],ticks := 10},{name := "refinery",takes := [(0,20)],gives := [(1,5),(2,9)],ticks := 5,power := 420},
  {name := "crack",takes := [(1,4),(3,3)],gives := [(2,3)],ticks := 2,power := 210},{name := "pump",gives := [(3,20)]},{name := "press",takes := [(2,20)],gives := [(4,2)]}]
def runs := oil.runs? [0,1,2,3,4] [(4,1)]
-- One refinery run gives 9 light and 15/4 more from its heavy oil.
#guard runs.any fun r => r.lookup 1 == some (40/51) && r.lookup 2 == some (50/51) && oil.balance r 1 == 0 && oil.balance r 4 == 1
#guard oil.runs? [0,1,4] [(4,1)] == none && oil.odd [0,1,4] [(4,1)] == ([],[1])
#guard (oil.runs? [0,1,4] [(4,1)] (spare := [1])).any fun r => oil.balance r 1 == 50/9
#guard oil.odd [1,4] [(4,1)] == ([0],[1])
-- A goal that would need a recipe to run backward has no answer.
#guard oil.runs? [0,1,2,3,4] [(4,1),(1,100)] == none
#guard oil.unmade == [] && oil.unused [4] == [] && oil.unused [] == [4] && oil.makeable [] == [0,3,1,2,4]
#guard oil.chain [4] == [4,1,0]

-- A loop: the mill needs a part of its own output. Items: 0 grain, 1 seed.
def mill : RecipeBook Nat := #[{name := "field",takes := [(1,1)],gives := [(0,3)],ticks := 60},{name := "thresh",takes := [(0,1)],gives := [(1,2)],ticks := 4}]
#guard mill.runs? [0,1] [(0,5)] == some [(0,2),(1,1)] && mill.machines [(0,2),(1,1)] == [(0,120),(1,4)]
#guard mill.unmade == []

-- Bread for two loaves in 60 ticks, with names as items.
def kitchen : RecipeBook String := #[{name := "sack",gives := [("flour",4)]},{name := "knead",takes := [("flour",3)],gives := [("dough",1)],ticks := 10},
  {name := "bake",takes := [("dough",1)],gives := [("bread",1)],ticks := 45}]
#guard (kitchen.machinesFor? 60 [0,1,2] [("bread",2)]).any fun m => m == [(0,1/40),(1,1/3),(2,3/2)] && RecipeBook.whole m == 4 && RecipeBook.perfect m == 120
#guard kitchen.power [(1,2)] == 0 && kitchen.flow [(0,1/2)] "flour" == 2 && kitchen.machinesFor? 60 [] [("bread",2)] == none
end GamelibTest.RecipeBook
