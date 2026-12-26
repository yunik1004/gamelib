import Gamelib.Verification.Balance.Lab

/-! Upgrades of one run: families, tiers, slots, prerequisites and offers by chance. Find upgrades that no player can ever get. -/

namespace Gamelib

namespace Lab

private def Dice.walk {A : Type} : List (A × Nat) → Nat → Option A
  | [],_ => none
  | (a,w) :: rest,n => if n < w then some a else walk rest (n-w)

private theorem Dice.walk_mem {A : Type} (l : List (A × Nat)) (n : Nat) {a : A} (h : walk l n = some a) : ∃ w, (a,w) ∈ l ∧ 0 < w := by
  induction l generalizing n with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨b,w⟩ := x
    simp only [walk] at h
    split at h
    · cases h; exact ⟨w,by simp,by omega⟩
    · obtain ⟨v,mem,pos⟩ := ih _ h
      exact ⟨v,by simp [mem],pos⟩

/-- Take one entry. An entry with the weight two comes twice as often as an entry with the weight one. Without a positive weight the answer is `none`. -/
def Dice.pick {A : Type} (d : Dice) (l : List (A × Nat)) : Option A × Dice :=
  let (n,d) := d.roll (l.map (·.2)).sum
  (walk l n,d)

/-- The entry is in the list and has a positive weight. -/
theorem Dice.pick_mem {A : Type} {d : Dice} {l : List (A × Nat)} {a : A} (h : (d.pick l).1 = some a) : ∃ w, (a,w) ∈ l ∧ 0 < w :=
  walk_mem l _ h

/-- Take up to `count` entries at different positions of the list, one after another. The answer is shorter if fewer entries have a positive weight. -/
def Dice.several {A : Type} (d : Dice) (l : List (A × Nat)) : Nat → List A × Dice
  | 0 => ([],d)
  | count+1 =>
    let (i,d) := d.pick (l.zipIdx.map fun ((_,w),i) => (i,w))
    match i.bind fun i => (l[i]?).map (i,·) with
    | none => ([],d)
    | some (i,(a,_)) =>
      let (rest,d) := d.several (l.eraseIdx i) count
      (a :: rest,d)

theorem Dice.several_length {A : Type} (d : Dice) (l : List (A × Nat)) (count : Nat) : (d.several l count).1.length ≤ count := by
  induction count generalizing d l with
  | zero => simp [several]
  | succ n ih =>
    simp only [several]
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)

theorem Dice.several_mem {A : Type} {d : Dice} {l : List (A × Nat)} {count : Nat} {a : A} (h : a ∈ (d.several l count).1) :
    ∃ w, (a,w) ∈ l := by
  induction count generalizing d l with
  | zero => simp [several] at h
  | succ n ih =>
    simp only [several] at h
    split at h
    · simp at h
    · rename_i i b w eq
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨j,-,found⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨x,at_,same⟩ := Option.map_eq_some_iff.mp found
        cases same
        exact ⟨w,List.mem_of_getElem? at_⟩
      · obtain ⟨v,mem⟩ := ih h
        exact ⟨v,List.mem_of_mem_eraseIdx mem⟩

end Lab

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
