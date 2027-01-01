import Gamelib.Simulation.RecipeBook
import Gamelib.World.Rules.MatterCraft
import Gamelib.World.Rules.MatterGrow

/-! Numbers about recipes, growers and machines without a run. This file has no rule. It turns the recipes of `craft` into a `RecipeBook`, whose functions tell the machines for a goal, perfect ratios,
raw goods, power, by-products and goods without a maker or a use. So a game writes its recipes once. -/

namespace Gamelib.World.Matter

/-- The same recipes for exact calculations. One second has `rate` ticks. `speed` gives the speed of a station and `draw` its watts, by the name in `at_`. A time is rounded to whole ticks, at least
one. -/
def bookOf (l : List Craft) (rate : Nat := 40) (speed : String → Float := fun _ => 1) (draw : String → Nat := fun _ => 0) : RecipeBook String :=
  (l.map fun r => {name := r.name,takes := r.takes,gives := r.gives,ticks := max 1 (whole (r.seconds*rate.real/max 1e-9 (speed r.at_) + 0.5)),power := draw r.at_}).toArray

/-- The stations for a goal in goods for each second: the name of a recipe and the exact number of stations that always work. A good without a recipe comes from outside: its name stands in the list
with the number of units for each second. `none` means that the recipes cannot do it without a rest. `spare` lists goods that can pile up. -/
def stationsFor? (l : List Craft) (goal : List (String × Rat)) (spare : List String := []) (rate : Nat := 40) (speed : String → Float := fun _ => 1) : Option (List (String × Rat)) :=
  let book := bookOf l rate speed
  if goal.any fun (g,_) => !book.items.contains g then none else
  let book := book ++ (book.unmade.map fun g => ({name := g,gives := [(g,1)],ticks := rate} : Recipe String)).toArray
  (book.machinesFor? rate (book.chain (goal.map (·.1))) goal spare).map fun m => m.map fun (i,x) => ((book.recipe i).name,x)

/-- The times in seconds of all harvests up to `time`, if the thing always has what it needs and somebody reaps at once. -/
def Grower.harvests (g : Grower) (time : Float) : List Float := match g.again with
  | none => if g.seconds ≤ time then [g.seconds] else []
  | some again =>
    let n := if time < g.seconds then 0 else 1 + whole ((time - g.seconds)/max 1e-3 again + 1e-6)
    (List.range (if g.most = 0 then n else min n g.most)).map fun k => g.seconds + k.real*again

/-- What one plot brings in `time` seconds after the price of the seeds. A thing with one harvest starts again at once. `price` gives the coins for each good, and `mood` is its part from 0 to 1. -/
def Grower.profit (g : Grower) (price : String → Float) (seed time : Float) (mood : Float := 0) : Float :=
  let one := g.gives.foldl (fun s (x,n) => s + (whole (n.real*(1 + g.bonus*mood) + 1e-6)).real*price x) 0
  if g.again.isNone then (whole (time/max 1e-3 g.seconds + 1e-6)).real*(one - seed) else (g.harvests time).length.real*one - seed

/-- The goods that a machine costs. `price` gives the bill for each `kind` of thing. -/
def billOf (price : String → List (String × Nat)) (machine : List Thing) : List (String × Nat) :=
  (machine.flatMap fun t => price t.kind).foldl (fun l (g,n) => if l.any (·.1 == g) then l.map fun (h,m) => if h == g then (h,m+n) else (h,m) else l ++ [(g,n)]) []

/-- The stations that stand still now, and why, see `craft`. The station with `full` before one with `starved` shows where a line is too slow. -/
def haltsOf (w : World) : List (Id × String) := (w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else (t.fact? "halt").bind fun h => if h == "" then none else some (i,h)).toList

end Gamelib.World.Matter
