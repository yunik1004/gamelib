import Gamelib.Simulation.Exchange.Sequence

/-! Compare observed inventories with ordered exchanges. Count the items with a hash map. -/

namespace Gamelib

inductive LedgerIssue (K : Type) where
  | unfunded (index : Nat)
  | count (kind : K) (expected actual : Nat)
  deriving Repr, DecidableEq

namespace Exchange
variable {K : Type} [DecidableEq K]

def inventory (items : List K) : Stock K := fun k => items.count k

/-- Compare the declared stock changes with all observed item counts.
The first unpaid exchange has a zero-based index. -/
def discrepancy? [Hashable K] (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  match runChecked (inventory before) es with
  | .error index => some (.unfunded index)
  | .ok stock =>
    ((before ++ after ++ kinds es).eraseDups.find? fun k => stock k != after.count k).map
      fun k => .count k (stock k) (after.count k)

private theorem find_eraseDups (xs : List K) (p : K → Bool) :
    xs.eraseDups.find? p = xs.find? p := by
  suffices ∀ seen : List K, (List.eraseDupsBy.loop (· == ·) xs seen).find? p =
      (seen.reverse ++ xs).find? p from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro seen
    rw [List.eraseDupsBy.loop]
    cases hx : seen.any (x == ·) with
    | false => simp [ih]
    | true =>
      rw [ih,List.find?_append,List.find?_append]
      cases found : seen.reverse.find? p with
      | some => rfl
      | none =>
        have known : x ∈ seen.reverse := by simpa using hx
        have skip := List.find?_eq_none.mp found x known
        simp [skip]

variable [Hashable K]

/-- Inspect the opening items, closing items, then the costs and outputs of
each exchange in order. A repeated kind cannot change the first mismatch. -/
theorem discrepancy_eq_find (before after : List K) (es : List (Exchange K)) :
    discrepancy? before after es = match runChecked (inventory before) es with
    | .error index => some (.unfunded index)
    | .ok stock =>
      ((before ++ after ++ es.flatMap (fun e => (e.costs ++ e.outputs).map Prod.fst)).find?
        fun k => stock k != after.count k).map fun k => .count k (stock k) (after.count k) := by
  rw [discrepancy?]
  split
  · rfl
  · simp only [kinds,find_eraseDups,List.find?_append]

private def countItems (counts : Balances K) : List K → Balances K
  | [] => counts
  | k :: rest => countItems (counts.insert k (counts[k]?.getD 0 + 1)) rest

/-- Store the multiplicity of each item in a reusable balance map. -/
def inventoryCounts (items : List K) : Balances K :=
  countItems ∅ items

theorem inventoryCounts_eq (items : List K) :
    readStock (fun _ => 0) (inventoryCounts items) = inventory items := by
  funext k
  have loop (xs : List K) (counts : Balances K) :
      (countItems counts xs)[k]?.getD 0 = counts[k]?.getD 0 + xs.count k := by
    induction xs generalizing counts with
    | nil => simp [countItems]
    | cons j xs ih =>
      rw [countItems, ih, Std.HashMap.getElem?_insert, List.count_cons]
      by_cases h : j = k <;> simp [h] <;> omega
  have count := loop items ∅
  simp at count
  unfold inventoryCounts readStock inventory
  cases h : (countItems (∅ : Balances K) items)[k]? <;> simp [h] at count ⊢ <;> assumption


/-- Count one unit per list entry. Return the first kind in requirement order
whose total exceeds the available count, with the number of units missing.
Extra items are allowed. An empty requirement list always returns `none`. -/
def firstMissingItem? (required available : List K) : Option (K × Nat) :=
  let need := readStock (fun _ => 0) (inventoryCounts required)
  let haveItems := readStock (fun _ => 0) (inventoryCounts available)
  (required.find? fun k => haveItems k < need k).map fun k => (k, need k - haveItems k)

/-- A clear result means every required copy is available, in any order. -/
theorem firstMissingItem_eq_none_iff (required available : List K) :
    firstMissingItem? required available = none ↔ ∀ k, required.count k ≤ available.count k := by
  simp only [firstMissingItem?, inventoryCounts_eq, inventory, Option.map_eq_none_iff,
    List.find?_eq_none, decide_eq_true_eq, Nat.not_lt]
  constructor
  · intro h k
    by_cases hk : k ∈ required
    · exact h k hk
    · simp [List.count_eq_zero_of_not_mem hk]
  · exact fun h k _ => h k

/-- A reported amount is positive and fills the entire deficit of its kind. -/
theorem firstMissingItem_spec {required available : List K} {k : K} {n : Nat}
    (h : firstMissingItem? required available = some (k,n)) :
    0 < n ∧ available.count k + n = required.count k := by
  simp only [firstMissingItem?, inventoryCounts_eq, inventory, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨j, found, rfl, rfl⟩ := h
  have lt := List.find?_some found
  simp only [decide_eq_true_eq] at lt
  omega

-- Follow the supplied order without flattening the exchange rows or enumerating map keys.
omit [Hashable K] [DecidableEq K] in
private def firstMismatch (before after : List K) (es : List (Exchange K)) (p : K → Bool) :=
  (before.find? p <|> after.find? p) <|> es.findSome? fun e =>
    (e.costs.find? (p ∘ Prod.fst) <|> e.outputs.find? (p ∘ Prod.fst)).map Prod.fst

omit [Hashable K] [DecidableEq K] in
private theorem firstMismatch_eq (before after : List K) (es : List (Exchange K)) (p : K → Bool) :
    firstMismatch before after es p =
      (before ++ after ++ es.flatMap (fun e => (e.costs ++ e.outputs).map Prod.fst)).find? p := by
  simp only [firstMismatch, List.find?_append, List.find?_flatMap, List.find?_map,
    Option.orElse_eq_orElse, Option.orElse_eq_or]

private def discrepancyCounted (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  let opening := inventoryCounts before
  match runChecked (readStock (fun _ => 0) opening) es with
  | .error index => some (.unfunded index)
  | .ok stock =>
    let closing := inventoryCounts after
    let observed := readStock (fun _ => 0) closing
    (firstMismatch before after es fun k => stock k != observed k).map fun k =>
      .count k (stock k) (observed k)

@[csimp] private theorem discrepancy_eq_counted : @discrepancy? = @discrepancyCounted := by
  funext K _ _ before after es
  rw [discrepancy_eq_find]
  simp only [discrepancyCounted, inventoryCounts_eq, firstMismatch_eq]
  rfl

theorem discrepancy_none (before after : List K) (es : List (Exchange K)) :
    discrepancy? before after es = none ↔ run (inventory before) es = some (inventory after) := by
  rw [discrepancy?,← runChecked_toOption]
  cases result : runChecked (inventory before) es with
  | error => simp [Except.toOption]
  | ok stock =>
    have h : run (inventory before) es = some stock := by rw [← runChecked_toOption,result]; rfl
    simp only [Except.toOption,Option.map_eq_none_iff,List.find?_eq_none,List.mem_eraseDups,
      bne_iff_ne,Decidable.not_not,Option.some.injEq]
    constructor
    · intro agree
      funext k
      by_cases present : k ∈ before ++ after ++ kinds es
      · exact agree k present
      simp at present
      rw [unchanged h present.2.2]
      simp [inventory,List.count_eq_zero_of_not_mem present.1,List.count_eq_zero_of_not_mem present.2.1]
    · rintro rfl
      exact fun _ _ => rfl

theorem discrepancy_count {before after : List K} {es : List (Exchange K)} {k : K} {n m : Nat}
    (hit : discrepancy? before after es = some (.count k n m)) :
    ∃ stock, run (inventory before) es = some stock ∧ stock k = n ∧ after.count k = m ∧ n ≠ m := by
  rw [discrepancy?] at hit
  split at hit
  · cases hit
  · rename_i stock ok
    obtain ⟨item,found,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    have settled : run (inventory before) es = some stock := by rw [← runChecked_toOption,ok]; rfl
    exact ⟨stock,settled,rfl,rfl,by simpa using List.find?_some found⟩

theorem discrepancy_unfunded {before after : List K} {es : List (Exchange K)} {index : Nat}
    (hit : discrepancy? before after es = some (.unfunded index)) :
    index < es.length ∧ (run (inventory before) (es.take index)).isSome ∧
      run (inventory before) (es.take (index+1)) = none := by
  rw [discrepancy?] at hit
  split at hit
  · rename_i failed bad
    cases hit
    exact runChecked_error bad
  · obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad

/-- With no declared exchanges the lists must agree up to order, including multiplicities. -/
theorem discrepancy_nil_iff (before after : List K) :
    discrepancy? before after [] = none ↔ before.Perm after := by
  rw [discrepancy_none,run,Option.some.injEq,List.perm_iff_count]
  exact funext_iff

end Exchange
end Gamelib
