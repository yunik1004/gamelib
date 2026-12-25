/-! List all short inputs, so that a test can check every case instead of a few samples. -/

namespace Gamelib.Words

variable {A : Type}

/-- All lists with `n` entries from `alphabet`. The last entry changes first. The result holds `alphabet.length ^ n` lists, so keep both
numbers small. An alphabet with repeated entries gives repeated lists. -/
def of (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 =>
    let rest := of alphabet n
    alphabet.flatMap fun a => rest.map (a :: ·)

/-- All lists with at most `n` entries from `alphabet`, the shorter ones first. -/
def upTo (alphabet : List A) (n : Nat) : List (List A) := (List.range (n+1)).flatMap (of alphabet)

/-- The list is complete, and it holds nothing else. -/
theorem mem_of {alphabet xs : List A} {n : Nat} :
    xs ∈ of alphabet n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [of]
  | succ n ih =>
    cases xs with
    | nil => simp [of]
    | cons x xs => simp [of,ih]; grind

theorem mem_upTo {alphabet xs : List A} {n : Nat} :
    xs ∈ upTo alphabet n ↔ xs.length ≤ n ∧ ∀ x ∈ xs, x ∈ alphabet := by
  simp only [upTo,List.mem_flatMap,List.mem_range,mem_of]
  constructor
  · rintro ⟨k,lt,rfl,all⟩
    exact ⟨by omega,all⟩
  · rintro ⟨le,all⟩
    exact ⟨xs.length,by omega,rfl,all⟩

theorem length_of (alphabet : List A) (n : Nat) : (of alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [of,List.length_flatMap,List.length_map,ih,List.map_const',List.sum_replicate_nat]
    rw [Nat.pow_succ,Nat.mul_comm]

end Gamelib.Words
