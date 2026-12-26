import Gamelib.Verification.Balance.Draw

/-! Upgrades of one run: families, tiers, slots, prerequisites and offers by chance. Find upgrades that no player can ever get. -/

namespace Gamelib

/-- An upgrade for one run. `K` names it, `F` is its family, `S` is a slot of the build and `H` is the state that it changes, for example a hero. A build holds one upgrade for each
slot. Each list of `needs` asks for one of its upgrades. `apply` receives the tier of the copy that the player took. -/
structure Perk (K F S H : Type) where
  key : K
  family : F
  slot : Option S := none
  needs : List (List K) := []
  apply : Nat → H → H
  deriving Inhabited

namespace Perk
variable {K F S H : Type} [DecidableEq K] [DecidableEq S]

def find? (pool : List (Perk K F S H)) (k : K) : Option (Perk K F S H) := pool.find? (·.key = k)

/-- The player can take this upgrade now: it is new, its slot is free and its needs are met. -/
def open_ (pool : List (Perk K F S H)) (owned : List K) (p : Perk K F S H) : Bool :=
  !owned.contains p.key && p.needs.all (·.any owned.contains) &&
    pool.all fun q => !(owned.contains q.key && p.slot.isSome && q.slot = p.slot)

/-- A player who owns `owned` can take the upgrades in this order. -/
def legal (pool : List (Perk K F S H)) (owned : List K) : List K → Bool
  | [] => true
  | k :: rest => (find? pool k).any (open_ pool owned) && legal pool (owned ++ [k]) rest

/-- All upgrades that can be offered now, each with its weight. -/
def choices (pool : List (Perk K F S H)) (owned : List K) (weight : Perk K F S H → Nat) : List (Perk K F S H × Nat) :=
  (pool.filter (open_ pool owned)).map fun p => (p,weight p)

/-- An offer of up to `count` different entries of the pool. Give a weight of zero to families that are not part of this offer. -/
def offer (pool : List (Perk K F S H)) (owned : List K) (count : Nat) (weight : Perk K F S H → Nat) (dice : Lab.Dice) :
    List (Perk K F S H) × Lab.Dice := dice.several (choices pool owned weight) count

/-- An offer holds only upgrades of the pool that the player can take. -/
theorem offer_open {pool : List (Perk K F S H)} {owned : List K} {count : Nat} {weight : Perk K F S H → Nat} {dice : Lab.Dice}
    {p : Perk K F S H} (h : p ∈ (offer pool owned count weight dice).1) : p ∈ pool ∧ open_ pool owned p = true := by
  obtain ⟨w,mem⟩ := Lab.Dice.several_mem h
  obtain ⟨q,here,same⟩ := List.mem_map.mp mem
  cases same
  exact List.mem_filter.mp here

/-- Apply the owned upgrades with their tiers in the order in which the player took them. Unknown names change nothing. -/
def build (pool : List (Perk K F S H)) (owned : List (K × Nat)) (h : H) : H :=
  owned.foldl (fun h (k,tier) => match find? pool k with | some p => p.apply tier h | none => h) h

/-- Orders of upgrades that end with `k`. Each stage keeps up to `most` of them. -/
private def grow (pool : List (Perk K F S H)) (most : Nat) : Nat → List K → List K → K → List (List K)
  | 0,_,_,_ => []
  | n+1,path,taken,k =>
    if taken.contains k then [taken] else if path.contains k then [] else
    match find? pool k with
    | none => []
    | some p =>
      let states := p.needs.foldl (init := [taken]) fun states group =>
        ((states.flatMap fun t => group.flatMap (grow pool most n (k :: path) t ·)).eraseDups).take most
      states.filterMap fun t => if open_ pool t p then some (t ++ [k]) else none

/-- Search for an order in which a player with an empty build can get the upgrade. The search keeps up to `most` states for each group of needs. So `none` means that the
search found no order. It is no proof. -/
def reach? (pool : List (Perk K F S H)) (k : K) (most : Nat := 1000) : Option (List K) :=
  (grow pool most (pool.length+1) [] [] k).find? fun order => order.contains k && legal pool [] order

/-- The order of the answer works and holds the upgrade. -/
theorem reach?_legal {pool : List (Perk K F S H)} {k : K} {most : Nat} {order : List K} (h : reach? pool k most = some order) :
    k ∈ order ∧ legal pool [] order = true := by
  have := List.find?_some h
  simpa using this

inductive Issue (K : Type) where
  | repeated (k : K)
  /-- A need names an upgrade outside the pool. -/
  | unknown (k need : K)
  /-- The search finds no order that leads to this upgrade, for example because its needs share a slot. -/
  | unreachable (k : K)
  deriving Repr, DecidableEq

def issues (pool : List (Perk K F S H)) : List (Issue K) :=
  let keys := pool.map (·.key)
  ((keys.filter fun k => 1 < keys.count k).eraseDups.map .repeated) ++
  (pool.flatMap fun p => (p.needs.flatten.eraseDups.filter (!keys.contains ·)).map (.unknown p.key ·)) ++
  (keys.eraseDups.filter fun k => (reach? pool k).isNone).map .unreachable

/-- Without an issue, a legal order leads to each upgrade. -/
theorem issues_nil {pool : List (Perk K F S H)} (h : issues pool = []) {p : Perk K F S H} (mem : p ∈ pool) :
    ∃ order, p.key ∈ order ∧ legal pool [] order = true := by
  have rest := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2) p.key
    (List.mem_eraseDups.mpr (List.mem_map_of_mem mem))
  cases e : reach? pool p.key with
  | none => simp [e] at rest
  | some order => exact ⟨order,reach?_legal e⟩

end Perk
end Gamelib
