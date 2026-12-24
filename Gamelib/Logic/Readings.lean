/-! Compare the rules that conflicting sources describe. Find the inputs on
which every rule agrees and the observations that separate them. -/

namespace Gamelib

/-- One interpretation of a disputed rule. Name the source in the label. -/
structure Reading (I O : Type) where
  label : String
  rule : I → O

/-- Candidate rules in the order supplied. The list can omit the actual rule. -/
abbrev Readings (I O : Type) := List (Reading I O)

namespace Readings
variable {I O : Type} [DecidableEq O] (rs : Readings I O)

/-- The combined result for one input. A split keeps every label and output
in reading order. -/
inductive Verdict (O : Type) where
  | empty
  | agreed (output : O)
  | split (outputs : List (String × O))
  deriving Repr, DecidableEq

/-- Apply every reading to one input. Return a common output only if the list
is nonempty and all readings give that output. Agreement covers the supplied
readings. It does not establish how the game behaves. -/
def verdict (input : I) : Verdict O :=
  match rs with
  | [] => .empty
  | r :: rest =>
    if rest.all fun s => s.rule input = r.rule input then .agreed (r.rule input)
    else .split ((r :: rest).map fun s => (s.label, s.rule input))

theorem verdict_agreed_iff (input : I) (output : O) :
    rs.verdict input = .agreed output ↔ rs ≠ [] ∧ ∀ r ∈ rs, r.rule input = output := by
  cases rs with
  | nil => simp [verdict]
  | cons r rest =>
    simp only [verdict]
    split <;> rename_i h <;> simp at h ⊢ <;> grind

/-- Test whether two readings give different outputs for the input. -/
def separates (input : I) : Bool :=
  match rs with
  | [] => false
  | r :: rest => rest.any fun s => s.rule input ≠ r.rule input

theorem separates_iff (input : I) :
    rs.separates input = true ↔ ∃ r ∈ rs, ∃ s ∈ rs, r.rule input ≠ s.rule input := by
  cases rs with
  | nil => simp [separates]
  | cons r rest => simp [separates]; grind

/-- Return the first case on which the readings differ. Use it to choose an
observation. `none` covers only the supplied cases. -/
def firstSeparating? (cases : List I) : Option I := cases.find? rs.separates

theorem firstSeparating?_eq_none_iff (cases : List I) :
    rs.firstSeparating? cases = none ↔
      ∀ x ∈ cases, ∀ r ∈ rs, ∀ s ∈ rs, r.rule x = s.rule x := by
  simp only [firstSeparating?, List.find?_eq_none, separates_iff]
  grind

/-- Return the first case for which every reading gives a different output.
One reliable observation of this case leaves at most one reading. -/
def firstDecisive? (cases : List I) : Option I :=
  cases.find? fun x => decide (rs.map (·.rule x)).Nodup

/-- Keep the readings that match every observation, in reading order.
An empty result means that no supplied reading explains the observations. -/
def consistent (observed : List (I × O)) : Readings I O :=
  rs.filter fun r => observed.all fun (x, y) => r.rule x = y

theorem mem_consistent_iff (observed : List (I × O)) (r : Reading I O) :
    r ∈ rs.consistent observed ↔ r ∈ rs ∧ ∀ p ∈ observed, r.rule p.1 = p.2 := by
  simp [consistent]

theorem consistent_append (first later : List (I × O)) :
    rs.consistent (first ++ later) = (rs.consistent first).consistent later := by
  simp [consistent, List.filter_filter, Bool.and_comm]

theorem consistent_sublist (observed : List (I × O)) : (rs.consistent observed).Sublist rs :=
  List.filter_sublist

/-- After an observation of a decisive case, at most one reading remains. -/
theorem firstDecisive?_spec {cases : List I} {x : I}
    (found : rs.firstDecisive? cases = some x) (y : O) :
    x ∈ cases ∧ (rs.consistent [(x, y)]).length ≤ 1 := by
  refine ⟨List.mem_of_find?_eq_some found, ?_⟩
  have nd : (rs.map (·.rule x)).Nodup := by
    have hit := (List.find?_eq_some_iff_append.mp found).1
    simpa using hit
  clear found
  induction rs with
  | nil => simp [consistent]
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    by_cases h : r.rule x = y
    · have other : rest.filter (fun s => decide (s.rule x = y)) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun s mem same => nd.1 s mem (same.trans h.symm)
      simp [consistent, h, other]
    · simpa [consistent, h] using ih nd.2

/-- Return the labels in reading order. -/
def labels : List String := rs.map Reading.label

end Readings
end Gamelib
