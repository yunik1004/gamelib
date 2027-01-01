import Gamelib.Core.Linear
import Gamelib.Logic.Unlock
import Gamelib.Simulation.Exchange.Basic

/-! Recipes with times: how many machines a production goal needs, as exact fractions ("perfect ratios"), with the raw demand, the power, by-products and recipes in a loop. Find items without a maker or
without a use. A recipe without inputs is a mine, a pump or a field. Rates count items for each tick. -/

namespace Gamelib

/-- One run of a machine. Items have any type `K`, such as names. `takes` and `gives` list items with their amounts, and `power` is what the machine draws while it works. -/
structure Recipe (K : Type) where
  name : String
  takes : List (K × Nat) := []
  gives : List (K × Nat) := []
  ticks : Nat := 1
  power : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- All recipes of a game. Lists name a recipe by its position. -/
abbrev RecipeBook (K : Type) := Array (Recipe K)

namespace Recipe
variable {K : Type} [DecidableEq K]
/-- What one run adds to an item. It is negative for an item that the recipe uses up. -/
def net (r : Recipe K) (k : K) : Rat := (Exchange.amount r.gives k : Rat)-Exchange.amount r.takes k
def items (r : Recipe K) : List K := (r.takes ++ r.gives).map (·.1)
/-- The recipe without its time, for `Exchange.audit`, `Exchange.plan` and other searches. -/
def exchange (r : Recipe K) : Exchange K := ⟨r.takes,r.gives⟩
end Recipe

namespace RecipeBook
variable {K : Type} [DecidableEq K] (b : RecipeBook K)

def recipe (i : Nat) : Recipe K := b.getD i default
def items : List K := (b.toList.flatMap (·.items)).eraseDups
/-- Items that no recipe gives, unless it needs the same item. A plant that grows only from itself is in this list. The player must find these items. -/
def unmade : List K := b.items.filter fun k => !b.any fun r => r.gives.any (·.1 == k) && r.takes.all (·.1 != k)
/-- Items that no recipe uses and that are no goal. They fill the belts and the bags. -/
def unused (goals : List K) : List K := b.items.filter fun k => !goals.contains k && !b.any fun r => r.takes.any (·.1 == k)
/-- All items that the player can make from the items at the start, without regard to amounts. -/
def makeable (start : List K) : List K := Unlock.closure (b.toList.flatMap fun r => r.gives.map fun g => ⟨r.takes.map (·.1),g.1⟩) start

/-- The recipes behind some items: the first recipe that gives each item, unless `skip` names it, and so on down to recipes without inputs. `known` lists further recipes that belong to the way, such as one that uses up a by-product. -/
def chain (goals : List K) (skip : List Nat := []) (known : List Nat := []) : List Nat := go b.size known (goals ++ known.flatMap fun i => (b.recipe i).takes.map (·.1))
where go : Nat → List Nat → List K → List Nat
  | 0, use, _ => use
  | n+1, use, want =>
    let new := (want.filter fun k => !use.any fun i => 0 < (b.recipe i).net k).filterMap fun k => (List.range b.size).find? fun i => !skip.contains i && 0 < (b.recipe i).net k
    if new.isEmpty then use else let new := new.eraseDups; go n (use ++ new) (new.flatMap fun i => (b.recipe i).takes.map (·.1))

/-- What a list of recipes with their runs for each tick adds to an item. -/
def balance (runs : List (Nat × Rat)) (k : K) : Rat := (runs.map fun (i,x) => x*(b.recipe i).net k).sum
/-- All items that some recipes touch. -/
def touched (use : List Nat) : List K := (use.flatMap fun i => (b.recipe i).items).eraseDups
/-- The runs are not negative, and each item meets the goal: exactly, or with a surplus if it is in `spare`. -/
def meets (goal : List (K × Rat)) (spare : List K) (runs : List (Nat × Rat)) : Bool := runs.all (fun (_,x) => 0 ≤ x) &&
  (b.touched (runs.map (·.1)) ++ goal.map (·.1)).all fun k => let have_ := b.balance runs k; let want := (goal.lookup k).getD 0; if spare.contains k then want ≤ have_ else have_ == want
/-- Runs for each tick that make the goal, in items for each tick. By-products and loops are fine. `spare` lists items that can pile up or leave the game, such as slag.
The answer needs one recipe for each item that is not spare. `none` means that this set of recipes has no exact answer: `odd` tells more. -/
def runs? (use : List Nat) (goal : List (K × Rat)) (spare : List K := []) : Option (List (Nat × Rat)) := do
  let use := use.eraseDups
  let items := (b.touched use).filter (!spare.contains ·)
  guard (items.length == use.length)
  let x ← Linear.solve (items.map fun k => (use.map (fun i => (b.recipe i).net k) ++ [(goal.lookup k).getD 0]).toArray).toArray
  let out := use.zipIdx.map fun (i,n) => (i,(x.getD n #[]).getD 0 0)
  if b.meets goal spare out then return out else none

/-- An answer is real: no recipe runs backward, and each item that the recipes touch meets the goal. -/
theorem runs?_sound {use : List Nat} {goal : List (K × Rat)} {spare : List K} {runs : List (Nat × Rat)} (h : b.runs? use goal spare = some runs) :
    (∀ x ∈ runs, 0 ≤ x.2) ∧ ∀ k ∈ b.touched (runs.map (·.1)) ++ goal.map (·.1), if spare.contains k then (goal.lookup k).getD 0 ≤ b.balance runs k else b.balance runs k = (goal.lookup k).getD 0 := by
  have ok : b.meets goal spare runs = true := by
    simp only [runs?,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,x,_,h⟩ := h
    split at h
    · rename_i ok; cases h; exact ok
    · cases h
  simp only [meets,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,fun k hk => ?_⟩
  have := ok.2 k hk
  split at this <;> simp_all

/-- Why a set of recipes has no answer: items that it uses and does not make, and items that it makes and nobody uses. Add a maker, add a use, or put the by-product into `spare`. -/
def odd (use : List Nat) (goal : List (K × Rat)) (spare : List K := []) : List K × List K :=
  let l := (b.touched use).filter (!spare.contains ·)
  (l.filter fun k => !use.any fun i => 0 < (b.recipe i).net k,l.filter fun k => (goal.lookup k).isNone && !use.any fun i => (b.recipe i).net k < 0)
/-- Machines that work without a break for these runs. -/
def machines (runs : List (Nat × Rat)) : List (Nat × Rat) := runs.map fun (i,x) => (i,x*(b.recipe i).ticks)
/-- Machines for a goal in items for each second. -/
def machinesFor? (rate : Nat) (use : List Nat) (goal : List (K × Rat)) (spare : List K := []) : Option (List (Nat × Rat)) := (b.runs? use (goal.map fun (k,x) => (k,x/rate)) spare).map b.machines
/-- Whole machines, each kind rounded up. -/
def whole (machines : List (Nat × Rat)) : Nat := (machines.map fun (_,x) => x.ceil.toNat).sum
/-- The least factor that makes each number of machines whole: the size of a perfect block. -/
def perfect (machines : List (Nat × Rat)) : Nat := machines.foldl (fun n (_,x) => Nat.lcm n x.den) 1
/-- The power that the working machines draw. -/
def power (machines : List (Nat × Rat)) : Rat := (machines.map fun (i,x) => x*(b.recipe i).power).sum
/-- Items of one kind that all machines together give for each tick. Compare it with the rate of one belt. -/
def flow (runs : List (Nat × Rat)) (k : K) : Rat := (runs.map fun (i,x) => x*Exchange.amount (b.recipe i).gives k).sum
end RecipeBook
end Gamelib
