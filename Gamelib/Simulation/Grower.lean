import Gamelib.Simulation.Bond
import Gamelib.Time.Almanac

/-! Things that give something after some days of care: crops, fruit trees, hens, cows, bees, a mine with a crew. Describe one with data. Then read its harvest days, the last day for a seed, the
profit of one plot, and the work that it asks for.

One unit is a plot or an animal. A day counts for the growth only if the unit gets care, from the player or from the weather. `Gamelib.Simulation.DayLife` plays whole days with these things. -/

namespace Gamelib

/-- `gives` lists the things of one harvest. The first harvest comes after `days` days of care and each next one after `again` more. Without `again` the harvest ends the unit, and `most` limits the
number of harvests. `feed` is used up by the care of one day. `setup` is the energy to start one unit and `work` the energy to care for it on one day.

`pool` names a field, a stable or another space that several kinds share. Without it each kind has its own.
`at_` is the place of all work with it, and an empty text allows every place. `when_` tells on which days a unit can start. With `dies` the unit is lost on the first day that does not fit the seasons and dates of `when_`, for example in the next season. `helps` lists weather that does
the care. After `patience` days in a row without care the unit is lost, and `none` means that it only waits.

`mood` is a meter with the deed "care" on each day with care. `bonus` holds the size of the harvest in percent for each level of the mood, and the last entry holds for all higher levels. -/
structure Grower (W : Type) where
  name : String
  price : Nat := 0
  gives : List (String × Nat)
  days : Nat
  again : Option Nat := none
  most : Option Nat := none
  feed : List (String × Nat) := []
  setup : Nat := 0
  work : Nat := 1
  pool : String := ""
  at_ : String := ""
  when_ : Almanac.When W := {}
  dies : Bool := false
  helps : List W := []
  patience : Option Nat := none
  mood : Option Bond := none
  bonus : List Nat := [100]
  deriving Repr, Inhabited, DecidableEq

namespace Grower
variable {W : Type} [DecidableEq W]

omit [DecidableEq W] in
/-- The name of the space that the units fill. -/
def space (g : Grower W) : String := if g.pool == "" then g.name else g.pool
/-- Some equal units that started together. `grown` counts the days with care and `dry` the days without care in a row. -/
structure Group (W : Type) where
  kind : Grower W
  count : Nat
  start : Nat
  grown : Nat := 0
  dry : Nat := 0
  taken : Nat := 0
  mood : Bond.State := default
  deriving Repr, Inhabited, DecidableEq

def plant (g : Grower W) (count day : Nat) : Group W := {kind := g,count,start := day,mood := (g.mood.map (·.begin_)).getD default}
/-- The days of care up to the next harvest. -/
def Group.goal (x : Group W) : Nat := x.kind.days + x.taken*x.kind.again.getD 0
def Group.ripe (x : Group W) : Bool := x.goal ≤ x.grown
/-- The harvest in percent of `gives`. -/
def Group.percent (x : Group W) : Nat := match x.kind.mood with
  | none => x.kind.bonus.headD 100
  | some b => x.kind.bonus.getD (min (b.level x.mood.points) (x.kind.bonus.length-1)) 100
/-- Take the harvest. The second part is what is left. It is `none` for a crop with one harvest and after the last one. An unripe group stays as it is. -/
def Group.reap (x : Group W) : List (String × Nat) × Option (Group W) :=
  if !x.ripe then ([],some x) else
  let left := x.kind.again.isSome && x.kind.most.all (x.taken+1 < ·)
  (x.kind.gives.map fun (k,n) => (k,x.count*n*x.percent/100),if left then some {x with taken := x.taken+1} else none)
/-- The end of a day. `cared` tells whether the player did the care. `tomorrow` is the number of the next day. A ripe unit that nobody reaps does not grow further. The answer is `none` if the unit is lost. -/
def Group.night (c : Almanac W) (x : Group W) (sky : Option W) (cared : Bool) (tomorrow : Nat) : Option (Group W) :=
  let good := cared || sky.any x.kind.helps.contains
  let mood := (x.kind.mood.map fun b => b.step x.mood (if good then ["care"] else [])).getD x.mood
  let y : Group W := {x with grown := if good && !x.ripe then x.grown+1 else x.grown, dry := if good then 0 else x.dry+1, mood}
  if x.kind.dies && !x.kind.when_.dated c tomorrow then none
  else if x.kind.patience.any (· ≤ y.dry) then none else some y

/-! ## Numbers without a simulation. All of them assume care on each day and a harvest on the first possible day. -/

/-- The unit lives on all days from the start to this day. -/
def lives (g : Grower W) (c : Almanac W) (start day : Nat) : Bool := !g.dies || NatRange.all (g.when_.dated c ·) start (day+1-start)
/-- The harvest days of one unit that starts on the day `start`, before the day `stop`. -/
def harvests (g : Grower W) (c : Almanac W) (start stop : Nat) : List Nat :=
  let days := match g.again with
    | none => [start+g.days]
    | some r => (List.range (min (g.most.getD (stop+1)) (stop+1))).map fun k => start+g.days+k*r
  (days.takeWhile (· < stop)).filter (g.lives c start ·)
omit [DecidableEq W] in
/-- The first harvest is never earlier than `days` days after the start. -/
theorem harvests_after {g : Grower W} {c : Almanac W} {start stop d : Nat} (h : d ∈ g.harvests c start stop) : start + g.days ≤ d ∧ d < stop := by
  unfold harvests at h
  have mem := (List.mem_filter.mp h).1
  constructor
  · have := (List.takeWhile_sublist _).subset mem
    split at this
    · simp at this; omega
    · simp only [List.mem_map] at this; obtain ⟨k,_,rfl⟩ := this; omega
  · simpa using List.all_eq_true.mp (List.all_takeWhile (l := _) (p := fun x => decide (x < stop))) d mem
/-- The way to each thing of the harvest, for `Almanac.earliest`. -/
def sources (g : Grower W) (needs : List String := []) : List (Almanac.Source String W) := g.gives.map fun (k,_) => ⟨k,g.when_,needs,g.days,g.dies⟩
/-- The last day of a year on which a new unit still gives something. A shop can warn after it. The search begins on the day `from_`. -/
def lastStart? (g : Grower W) (c : Almanac W) (from_ : Nat := 0) (days : Nat := c.yearLength) : Option Nat :=
  NatRange.findRev? (fun d => g.when_.may c d && g.lives c d (d+g.days)) from_ days

/-- The sum of a stay on one plot. `effort` counts energy, and `cost` counts seeds and feed. -/
structure Sum where
  harvests : Nat := 0
  income : Nat := 0
  cost : Nat := 0
  effort : Nat := 0
  deriving Repr, Inhabited, DecidableEq
def Sum.profit (s : Sum) : Int := (s.income : Int) - s.cost
/-- Keep one plot from `start` to just before `stop`. A crop with one harvest is planted again on the harvest day, if the new one still ripens. `price` gives the price of each thing. -/
def stay (g : Grower W) (c : Almanac W) (price : String → Nat) (start stop : Nat) : Sum := go (stop+1) start {}
where
  value (l : List (String × Nat)) : Nat := (l.map fun (k,n) => n*price k).sum
  go : Nat → Nat → Sum → Sum
    | 0,_,out => out
    | n+1,start,out =>
      if !g.when_.may c start then out else
      match (g.harvests c start stop).getLast? with
      | none => out
      | some last =>
        let count := (g.harvests c start stop).length
        let out : Sum := ⟨out.harvests+count,out.income+count*value g.gives,out.cost+g.price+(last-start)*value g.feed,out.effort+g.setup+(last-start)*g.work⟩
        if g.again.isNone && start < last then go n last out else out

end Grower
end Gamelib
