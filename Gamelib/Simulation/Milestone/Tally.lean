/-! Check a count threshold when only some milestone results are known.
Each key contributes zero or one. A missing result can take either value.
Supply the eligible keys or check membership before you supply only a count. -/

namespace Gamelib.Milestone

/-- A confirmed count and the number of unresolved results. -/
structure Tally where
  confirmed : Nat
  unresolved : Nat
  deriving Repr, DecidableEq

/-- Record one observation per known key. An observed failure uses a slot.
Reject repeated keys, even if the values agree. Reject more rows than slots. -/
def tally? {K : Type} [DecidableEq K] (total : Nat) (observed : List (K × Bool)) :
    Option Tally :=
  if observed.length ≤ total ∧ (observed.map Prod.fst).Nodup then
    some ⟨observed.countP Prod.snd, total - observed.length⟩
  else none

theorem tally?_eq_some_iff {K : Type} [DecidableEq K] {total : Nat}
    {observed : List (K × Bool)} {t : Tally} :
    tally? total observed = some t ↔
      observed.length ≤ total ∧ (observed.map Prod.fst).Nodup ∧
      t = ⟨observed.countP Prod.snd, total - observed.length⟩ := by
  simp [tally?, and_assoc, eq_comm]

/-- Count results against a roster. Reject duplicate roster keys, duplicate
observations and observations outside the roster. Omit unknown results. -/
def tallyFor? {K : Type} [DecidableEq K] (eligible : List K)
    (observed : List (K × Bool)) : Option Tally :=
  if eligible.Nodup ∧ (observed.map Prod.fst).all (· ∈ eligible) then
    tally? eligible.length observed
  else none

theorem tallyFor?_eq_some_iff {K : Type} [DecidableEq K] {eligible : List K}
    {observed : List (K × Bool)} {t : Tally} :
    tallyFor? eligible observed = some t ↔
      eligible.Nodup ∧ (∀ k ∈ observed.map Prod.fst, k ∈ eligible) ∧
      tally? eligible.length observed = some t := by
  simp [tallyFor?, List.all_eq_true, and_assoc, or_imp]

namespace Tally

/-- Return a decision if every possible count gives the same answer.
A count equal to the threshold qualifies. -/
def meets? (t : Tally) (target : Nat) : Option Bool :=
  if target ≤ t.confirmed then some true
  else if t.confirmed + t.unresolved < target then some false
  else none

/-- A positive answer covers every possible number of additional successes. -/
theorem meets?_true_iff (t : Tally) (target : Nat) :
    t.meets? target = some true ↔
      ∀ n ≤ t.unresolved, target ≤ t.confirmed + n := by
  constructor
  · intro h n _
    unfold meets? at h
    split at h
    · omega
    · split at h <;> contradiction
  · intro h
    simp [meets?, show target ≤ t.confirmed by simpa using h 0 (Nat.zero_le _)]

/-- A negative answer covers every possible number of additional successes. -/
theorem meets?_false_iff (t : Tally) (target : Nat) :
    t.meets? target = some false ↔
      ∀ n ≤ t.unresolved, t.confirmed + n < target := by
  constructor
  · intro h n hn
    unfold meets? at h
    split at h
    · contradiction
    · split at h
      · omega
      · contradiction
  · intro h
    have bound := h t.unresolved (Nat.le_refl _)
    simp [meets?,bound,show ¬target ≤ t.confirmed by omega]

/-- The two extreme assignments disagree exactly when the result is open. -/
theorem meets?_none_iff (t : Tally) (target : Nat) :
    t.meets? target = none ↔ t.confirmed < target ∧ target ≤ t.confirmed + t.unresolved := by
  unfold meets?
  split <;> simp_all <;> omega

end Tally
end Gamelib.Milestone
