/-! Minimum opening balances and settlement of ordered cash flows. -/

namespace Gamelib.Budget

/-- Signed changes in settlement order. No borrowing between settlements. -/
def required : List Int → Int
  | [] => 0
  | delta :: rest => max 0 (required rest - delta)

theorem required_nonneg (xs : List Int) : 0 ≤ required xs := by
  cases xs <;> simp only [required] <;> omega

/-- The first batch's net change offsets the second batch's reserve. -/
theorem required_append (xs ys : List Int) :
    required (xs ++ ys) = max (required xs) (required ys - xs.sum) := by
  induction xs with
  | nil => simp [required, Int.max_eq_right (required_nonneg ys)]
  | cons d ds ih =>
    simp only [List.cons_append, required, ih, List.sum_cons]
    omega

-- Track the largest deficit seen so far without retaining the call stack.
private def reserveFrom (peak balance : Int) : List Int → Int
  | [] => max peak (-balance)
  | delta :: rest => reserveFrom (max peak (-balance)) (balance + delta) rest

private theorem reserveFrom_eq (peak balance : Int) (xs : List Int) :
    reserveFrom peak balance xs = max peak (required xs - balance) := by
  induction xs generalizing peak balance with
  | nil => simp [reserveFrom, required]
  | cons d ds ih =>
    rw [reserveFrom, ih, required]
    omega

private def requiredTR := reserveFrom 0 0

@[csimp] private theorem required_eq : required = requiredTR := by
  unfold requiredTR
  funext xs
  rw [reserveFrom_eq]
  have := required_nonneg xs
  omega

def solvent (initial : Int) : List Int → Prop
  | [] => 0 ≤ initial
  | delta :: rest => 0 ≤ initial ∧ solvent (initial + delta) rest

/-- The reserve is both necessary and sufficient, including the opening balance. -/
theorem solvent_iff (initial : Int) (changes : List Int) :
    solvent initial changes ↔ required changes ≤ initial := by
  induction changes generalizing initial with
  | nil => simp [solvent, required]
  | cons d ds ih =>
    rw [solvent, required, ih]
    omega

/-- Return the final balance in one pass. Reject a negative opening balance or any
intermediate deficit, even if a later deposit would cover it. -/
def closing? (cash : Int) : List Int → Option Int
  | [] => if cash < 0 then none else some cash
  | delta :: rest => if cash < 0 then none else closing? (cash + delta) rest

theorem closing_eq (cash : Int) (xs : List Int) :
    closing? cash xs = if required xs ≤ cash then some (cash + xs.sum) else none := by
  induction xs generalizing cash with
  | nil => simp [closing?,required]; split <;> split <;> first | rfl | omega
  | cons d ds ih =>
    simp only [closing?,ih,required,List.sum_cons,Int.add_assoc]
    grind

theorem closing_isSome (cash : Int) (xs : List Int) :
    (closing? cash xs).isSome ↔ solvent cash xs := by
  rw [closing_eq, solvent_iff]
  split <;> simp_all

theorem solvent_append (cash : Int) (xs ys : List Int) :
    solvent cash (xs ++ ys) ↔ solvent cash xs ∧ solvent (cash + xs.sum) ys := by
  simp only [solvent_iff, required_append]
  omega

/-- Chain two settlement batches. A rejected first batch cannot be refinanced by the second. -/
theorem closing_append (cash : Int) (xs ys : List Int) :
    closing? cash (xs ++ ys) = (closing? cash xs).bind (fun next => closing? next ys) := by
  induction xs generalizing cash with
  | nil =>
    simp only [List.nil_append, closing?]
    split
    · cases ys <;> simp_all [closing?]
    · rfl
  | cons d ds ih =>
    simp only [List.cons_append, closing?]
    split <;> simp [ih]

/-- Closing balance and gross flows in one unit. The opening balance contributes
to neither flow. Keep refunds separate if they must not count as receipts. -/
structure Statement where
  balance : Int
  received : Nat
  spent : Nat
  deriving Repr, DecidableEq

/-- Apply signed changes in order. Stop at the first negative balance.
A zero change leaves all totals unchanged. -/
def Statement.apply? (s : Statement) : List Int → Option Statement
  | [] => if s.balance < 0 then none else some s
  | d :: ds => if s.balance < 0 then none else
      Statement.apply? ⟨s.balance + d, s.received + d.toNat, s.spent + (-d).toNat⟩ ds

/-- Start a statement with no prior receipts or spending. -/
def statement? (cash : Int) (xs : List Int) : Option Statement :=
  Statement.apply? ⟨cash,0,0⟩ xs

theorem Statement.balance_apply (s : Statement) (xs : List Int) :
    (s.apply? xs).map Statement.balance = closing? s.balance xs := by
  induction xs generalizing s with
  | nil => simp [apply?,closing?]; split <;> rfl
  | cons d ds ih =>
    simp only [apply?,closing?]
    split
    · rfl
    · exact ih _

theorem Statement.apply_append (s : Statement) (xs ys : List Int) :
    s.apply? (xs ++ ys) = (s.apply? xs).bind (·.apply? ys) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append, apply?]
    split
    · cases ys <;> simp_all [apply?]
    · rfl
  | cons d ds ih =>
    simp only [List.cons_append,apply?]
    split
    · rfl
    · exact ih _

theorem Statement.totals {s t : Statement} {xs : List Int} (h : s.apply? xs = some t) :
    t.received = s.received + (xs.map Int.toNat).sum ∧
    t.spent = s.spent + (xs.map fun d => (-d).toNat).sum ∧
    s.balance + t.received + s.spent = t.balance + t.spent + s.received := by
  induction xs generalizing s with
  | nil =>
    simp [apply?] at h
    obtain ⟨_,rfl⟩ := h
    simp
    omega
  | cons d ds ih =>
    rw [apply?] at h
    split at h
    · contradiction
    · have step := ih h
      simp only [List.map_cons,List.sum_cons] at *
      omega

/-- One funding source. The limit applies to one bill. Use the same unit
for the bill, the balance and the limit. Each row has a separate balance. -/
structure Fund (K : Type) where
  key : K
  balance : Nat
  limit : Nat
  deriving Repr, DecidableEq, Inhabited

variable {K : Type}

def Fund.available (f : Fund K) := min f.balance f.limit

structure Debit (K : Type) where
  key : K
  paid : Nat
  remaining : Nat
  deriving Repr, DecidableEq, Inhabited

structure Coverage (K : Type) where
  debits : List (Debit K)
  shortfall : Nat
  deriving Repr, DecidableEq

private def draw (rev : List (Debit K)) (due : Nat) : List (Fund K) → Coverage K
  | [] => ⟨rev.reverse,due⟩
  | f :: rest =>
    let paid := min due f.available
    draw (⟨f.key,paid,f.balance-paid⟩ :: rev) (due-paid) rest

/-- Quote a payment in priority order. Keep every row, including unused funds.
Treat repeated keys as separate sources. The caller decides whether to
apply the debits when a shortfall remains. -/
def cover (due : Nat) (funds : List (Fund K)) : Coverage K :=
  draw [] due funds

private theorem draw_eq (rev : List (Debit K)) (due : Nat) (funds : List (Fund K)) :
    draw rev due funds =
      ⟨rev.reverse ++ (cover due funds).debits,(cover due funds).shortfall⟩ := by
  induction funds generalizing rev due with
  | nil => simp [draw,cover]
  | cons f rest ih =>
    simp only [cover,draw]
    rw [ih _ _,ih [_] _]
    simp

theorem cover_cons (due : Nat) (f : Fund K) (rest : List (Fund K)) :
    cover due (f :: rest) =
      let paid := min due f.available
      let tail := cover (due-paid) rest
      ⟨⟨f.key,paid,f.balance-paid⟩ :: tail.debits,tail.shortfall⟩ := by
  unfold cover
  rw [draw, draw_eq]
  rfl

/-- Each debit preserves its source key and accounts for its full balance. -/
theorem cover_rows (due : Nat) (funds : List (Fund K)) :
    (cover due funds).debits.map Debit.key = funds.map Fund.key ∧
    ∀ pair ∈ funds.zip (cover due funds).debits,
      pair.2.paid ≤ pair.1.limit ∧ pair.2.paid + pair.2.remaining = pair.1.balance := by
  induction funds generalizing due with
  | nil => simp [cover,draw]
  | cons f rest ih =>
    simp only [cover_cons,List.map_cons,List.zip_cons_cons,List.mem_cons]
    refine ⟨congrArg _ (ih _).1,?_⟩
    rintro pair (rfl | mem)
    · simp only [Fund.available]
      constructor <;> omega
    · exact (ih _).2 pair mem

/-- There is one debit for each input row, even if the payment is zero. -/
@[simp] theorem cover_length (due : Nat) (funds : List (Fund K)) :
    (cover due funds).debits.length = funds.length := by
  simpa using congrArg List.length (cover_rows due funds).1

theorem cover_shortfall (due : Nat) (funds : List (Fund K)) :
    (cover due funds).shortfall = due - (funds.map Fund.available).sum := by
  induction funds generalizing due with
  | nil => simp [cover,draw]
  | cons f rest ih =>
    simp only [cover_cons,List.map_cons,List.sum_cons,ih]
    omega

theorem cover_conservation (due : Nat) (funds : List (Fund K)) :
    ((cover due funds).debits.map Debit.paid).sum + (cover due funds).shortfall = due := by
  induction funds generalizing due with
  | nil => simp [cover,draw]
  | cons f rest ih =>
    simp only [cover_cons,List.map_cons,List.sum_cons,Nat.add_assoc,ih]
    omega

/-- Use the first group's shortfall as the bill for the next group. -/
theorem cover_append (due : Nat) (first second : List (Fund K)) :
    cover due (first ++ second) =
      let a := cover due first
      let b := cover a.shortfall second
      ⟨a.debits ++ b.debits,b.shortfall⟩ := by
  induction first generalizing due with
  | nil => simp [cover,draw]
  | cons f rest ih => simp only [List.cons_append,cover_cons,ih,List.cons_append]

end Gamelib.Budget
