import Gamelib.Simulation.Exchange.Batch
import Gamelib.Verification.Ledger.Inventory

/-! Compare observed inventories with ordered exchanges using hash maps for quantities. -/

namespace Gamelib.Exchange

variable {K : Type} [DecidableEq K] [Hashable K]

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

/-- Return the first unpaid exchange, or the first count mismatch in opening,
closing and transaction order. Hash collisions do not affect this priority. -/
def discrepancyIndexed? (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  let opening := inventoryCounts before
  match runIndexed (readStock (fun _ => 0) opening) es with
  | .error index => some (.unfunded index)
  | .ok stock =>
    let closing := inventoryCounts after
    let observed := readStock (fun _ => 0) closing
    (firstMismatch before after es fun k => stock k != observed k).map fun k =>
      .count k (stock k) (observed k)

theorem discrepancyIndexed_eq (before after : List K) (es : List (Exchange K)) :
    discrepancyIndexed? before after es = discrepancy? before after es := by
  rw [discrepancy_eq_find]
  simp only [discrepancyIndexed?, runIndexed_eq, inventoryCounts_eq, firstMismatch_eq]
  rfl

end Gamelib.Exchange
