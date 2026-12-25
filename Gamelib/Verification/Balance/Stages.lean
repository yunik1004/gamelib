import Gamelib.Verification.Balance.Lab

/-! Look at the stages of a run and at choices that depend on a plan. Find a stage that ends too many runs, a stage that nobody
fears, lengths outside a range and choices that no plan or every plan wants. -/

namespace Gamelib.Lab
variable {A B : Type}

/-! ## Losses for each stage -/

/-- The runs that arrive at each stage and the runs that end there. An entry `none` is a run that ends nowhere, so it is a win. A run that ends at stage
`n` passed all stages before it. An entry past the last stage counts as an arrival at each stage. -/
def hazard (stages : Nat) (ends : List (Option Nat)) : List (Nat × Nat) :=
  (List.range stages).map fun s => (ends.countP fun | none => true | some e => s ≤ e,ends.countP (· == some s))

/-- Stages that end more than `high` of the runs that arrive. A stage with fewer than `least` arrivals gives no answer. -/
def spikes (rows : List (Nat × Nat)) (high : Rat) (least : Nat := 50) : List Nat :=
  (rows.zipIdx.filter fun ((come,gone),_) => least ≤ come && come*high < gone).map (·.2)

/-- Stages with fewer than `least` arrivals. `spikes` says nothing about them, so check this list too. -/
def rarely (rows : List (Nat × Nat)) (least : Nat := 50) : List Nat := (rows.zipIdx.filter fun ((come,_),_) => come < least).map (·.2)

/-- With enough arrivals, a stage without a spike ends at most the given share of the runs. -/
theorem spikes_nil {rows : List (Nat × Nat)} {high : Rat} {least i come gone : Nat} (h : spikes rows high least = [])
    (row : rows[i]? = some (come,gone)) (many : least ≤ come) : (gone : Rat) ≤ come*high := by
  have mem : ((come,gone),i) ∈ rows.zipIdx := List.mem_zipIdx_iff_getElem?.mpr row
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) _ mem
  exact Rat.not_lt.mp (by simpa [many] using this)

/-! ## Lengths -/

/-- The share of values from `low` to `high`, or zero for an empty list. -/
def within (low high : Nat) (l : List Nat) : Rat := (l.countP fun n => low ≤ n && n ≤ high : Nat)/(l.length : Rat)

/-- The least value that is not below `percent` of all values. The answer is `none` for an empty list. -/
def quantile (percent : Nat) (l : List Nat) : Option Nat :=
  let l := l.mergeSort
  l[min (l.length-1) (l.length*percent/100)]?

/-! ## Choices that depend on a plan -/

/-- Choices that are worth less than `least` in every plan. Nobody takes them. An item for one plan only is not in this list. -/
def idle (choices : List A) (plans : List B) (worth : A → B → Rat) (least : Rat) : List A :=
  choices.filter fun a => plans.all fun b => worth a b < least

/-- Choices among the best `count` in every plan. Then the plan does not matter for them, and an offer with one of them is no decision. The list is empty without a plan. -/
def staples (choices : List A) (plans : List B) (worth : A → B → Rat) (count : Nat := 1) : List A :=
  if plans.isEmpty then [] else
  let rows := plans.map fun b => choices.map (worth · b)
  (choices.zipIdx.filter fun (_,i) => rows.all fun row => row.countP (row.getD i 0 < ·) < count).map (·.1)

theorem idle_nil {choices : List A} {plans : List B} {worth : A → B → Rat} {least : Rat} (h : idle choices plans worth least = [])
    {a : A} (mem : a ∈ choices) : ∃ b ∈ plans, least ≤ worth a b := by
  have := List.filter_eq_nil_iff.mp h a mem
  simp only [List.all_eq_true,decide_eq_true_eq,Classical.not_forall] at this
  obtain ⟨b,hb,ok⟩ := this
  exact ⟨b,hb,Rat.not_lt.mp ok⟩

end Gamelib.Lab
