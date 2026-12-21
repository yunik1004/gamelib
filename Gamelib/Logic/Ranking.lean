import Gamelib.Core.Foundation.Sum

/-! Rank candidates by ordered keys or count votes for eligible choices. -/

namespace Gamelib

/-- Compare keys in declaration order, stopping at the first difference. -/
def byKeys {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Ordering :=
  match keys with
  | [] => .eq
  | k :: rest => match k a b with
    | .eq => byKeys rest a b
    | ord => ord

/-- Compare the values returned by `read` in ascending order. -/
def ascending {T Key : Type} [Ord Key] (read : T → Key) (a b : T) :=
  compare (read a) (read b)

/-- A non-strict comparator suitable for stable sorting with List.mergeSort. -/
def preferBy {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Bool :=
  byKeys keys a b != .gt

/-- Keep the preferred item in one left-to-right pass. Use a non-strict comparator
to retain the first item on ties. An empty list returns `none`. -/
def bestBy? {A : Type} (le : A → A → Bool) (xs : List A) : Option A :=
  xs.foldl (fun current x => some (current.elim x (fun y => if le y x then y else x))) none

/-- With a total, transitive comparison, the scan selects exactly the first
element of the stable sort, even if several elements have equal keys. -/
theorem bestBy?_eq_head?_mergeSort {A : Type} {le : A → A → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (xs : List A) :
    bestBy? le xs = (xs.mergeSort le).head? := by
  let choose := fun a b : A => if le a b then a else b
  let pick := fun (acc : Option A) x => some (acc.elim x (fun y => choose y x))
  have assoc (a b c : A) : choose (choose a b) c = choose a (choose b c) := by
    unfold choose
    have ab := total a b
    have bc := total b c
    simp only [Bool.or_eq_true] at ab bc
    grind
  have head (x : A) (ys : List A) :
      ((x :: ys).mergeSort le).head? =
        some ((ys.mergeSort le).head?.elim x (choose x)) := by
    obtain ⟨l, r, all, tail, prior⟩ := List.mergeSort_cons trans total x ys
    have sorted := List.pairwise_mergeSort trans total (x :: ys)
    rw [all] at sorted ⊢
    rw [tail]
    cases l with
    | cons a as' =>
      have h := prior a (by simp)
      simp [Option.elim, choose, show le x a = false by simpa using h]
    | nil =>
      cases r with
      | nil => rfl
      | cons a as' =>
        have h : le x a := (List.pairwise_cons.mp sorted).1 a (by simp)
        simp [Option.elim, choose, h]
  have scan (ys : List A) (x : A) :
      ys.foldl pick (some x) = ((x :: ys).mergeSort le).head? := by
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih =>
      change ys.foldl pick (some (choose x y)) = _
      rw [ih, head, head x, head y]
      cases (ys.mergeSort le).head? <;> simp [Option.elim, assoc]
  cases xs with
  | nil => simp [bestBy?]
  | cons x xs => exact scan xs x

/-- The selected item belongs to the input and ranks at least as high as every candidate. -/
theorem bestBy?_spec {A : Type} {le : A → A → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) {xs : List A} {x : A}
    (found : bestBy? le xs = some x) :
    x ∈ xs ∧ ∀ y ∈ xs, le x y := by
  rw [bestBy?_eq_head?_mergeSort trans total] at found
  obtain ⟨ys, head⟩ := List.head?_eq_some_iff.mp found
  have sorted := List.pairwise_mergeSort trans total xs
  rw [head] at sorted
  have mem (y : A) : y ∈ xs ↔ y = x ∨ y ∈ ys := by
    rw [← List.mem_mergeSort (le := le), head, List.mem_cons]
  refine ⟨(mem x).mpr (.inl rfl), fun y hy => ?_⟩
  rcases (mem y).mp hy with rfl | tail
  · simpa using total y y
  · exact (List.pairwise_cons.mp sorted).1 y tail

private def leadersBy {α : Type} [DecidableEq α] (eligible : List α)
    (score : α → Nat) (minimum : Nat) : List α :=
  let scores := eligible.eraseDups.map fun x => (x, score x)
  let top := (scores.map Prod.snd).max?.getD 0
  scores.filterMap fun (x,n) => if minimum ≤ n ∧ top ≤ n then some x else none

private theorem mem_leadersBy {α : Type} [DecidableEq α] {eligible : List α}
    {score : α → Nat} {minimum : Nat} {x : α} :
    x ∈ leadersBy eligible score minimum ↔
      x ∈ eligible ∧ minimum ≤ score x ∧ ∀ y ∈ eligible, score y ≤ score x := by
  let counts := eligible.eraseDups.map score
  have greatest : counts.max?.getD 0 ≤ score x ↔
      ∀ y ∈ eligible, score y ≤ score x := by
    constructor
    · intro h y hy
      have mem : score y ∈ counts :=
        List.mem_map.mpr ⟨y,List.mem_eraseDups.mpr hy,rfl⟩
      exact Nat.le_trans (List.le_max?_getD_of_mem mem) h
    · intro h
      cases e : counts.max? with
      | none => exact Nat.zero_le _
      | some n =>
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.max?_mem e)
        exact h y (List.mem_eraseDups.mp hy)
  rw [← greatest]
  simp [leadersBy,counts,List.mem_filterMap,List.map_map,Function.comp_def]

/-- Return all eligible choices with the most votes if they meet the minimum.
Count each vote. Ignore votes for other choices. Keep each winner once, in
order of first appearance in `eligible`. If no vote is valid, the default
returns no winners and a minimum of zero returns all eligible choices. -/
def plurality {α : Type} [DecidableEq α] (eligible votes : List α) (minimum : Nat := 1) : List α :=
  leadersBy eligible (votes.count ·) minimum

/-- A winner meets the minimum and has at least as many votes as each eligible choice. -/
theorem mem_plurality {α : Type} [DecidableEq α] {eligible votes : List α} {minimum : Nat} {x : α} :
    x ∈ plurality eligible votes minimum ↔
      x ∈ eligible ∧ minimum ≤ votes.count x ∧ ∀ y ∈ eligible, votes.count y ≤ votes.count x :=
  mem_leadersBy

/-- Add the weights of all votes for one choice. Each row contributes separately. -/
def voteWeight {α : Type} [DecidableEq α] (votes : List (α × Nat)) (choice : α) : Nat :=
  sumBy (fun (x,w) => if x == choice then w else 0) votes

/-- Return the eligible choices with the greatest total weight if they meet the minimum.
Keep each winner once in order of first appearance in `eligible`. Ignore ineligible votes.
If all eligible totals are zero, only a minimum of zero returns the eligible choices. -/
def weightedPlurality {α : Type} [DecidableEq α] (eligible : List α)
    (votes : List (α × Nat)) (minimum : Nat := 1) : List α :=
  leadersBy eligible (voteWeight votes) minimum

/-- A winner meets the threshold and no eligible choice has a greater total weight. -/
theorem mem_weightedPlurality {α : Type} [DecidableEq α] {eligible : List α}
    {votes : List (α × Nat)} {minimum : Nat} {x : α} :
    x ∈ weightedPlurality eligible votes minimum ↔
      x ∈ eligible ∧ minimum ≤ voteWeight votes x ∧
      ∀ y ∈ eligible, voteWeight votes y ≤ voteWeight votes x :=
  mem_leadersBy

/-- Unit weights preserve the results and tie order of `plurality`. -/
theorem weightedPlurality_ones {α : Type} [DecidableEq α] (eligible votes : List α)
    (minimum : Nat) :
    weightedPlurality eligible (votes.map (·, 1)) minimum = plurality eligible votes minimum := by
  suffices voteWeight (votes.map (·, 1)) = (votes.count ·) by
    rw [weightedPlurality,this,plurality]
  funext x
  induction votes with
  | nil => simp [voteWeight]
  | cons y ys ih =>
    simp [voteWeight] at ih
    simp [voteWeight,List.count_cons,ih,Nat.add_comm]

end Gamelib
