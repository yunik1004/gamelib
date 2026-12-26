import Gamelib.Simulation.Exchange.Basic
import Gamelib.Simulation.Exchange.Indexed

/-! Settle exchanges in order. Find the first unpaid one, the opening stock that a sequence needs, and the shortfall. -/

namespace Gamelib.Exchange
variable {K : Type} [DecidableEq K]

/-- Run the exchanges in order. Each step must be affordable before crediting its outputs. -/
def run (s : Stock K) : List (Exchange K) → Option (Stock K)
  | [] => some s
  | e::es => (e.settle s).bind fun next => run next es

/-- Send the same quantity through the listed owners in order. Each owner
receives the items before forwarding them. An empty list gives one direct
transfer. Keep repeated owners and self-transfers in the event list. -/
def transferVia {I : Type} (sender recipient : I) (stops : List I)
    (item : K) (quantity : Nat) : List (Exchange (I × K)) :=
  match stops with
  | [] => [transfer sender recipient item quantity]
  | next :: rest =>
    transfer sender next item quantity :: transferVia next recipient rest item quantity

/-- Without fees or intervening actions, a route has the same final stock
and the same funding requirement as a direct transfer. -/
theorem run_transferVia {I : Type} [DecidableEq I] (sender recipient : I)
    (stops : List I) (item : K) (quantity : Nat) (s : Stock (I × K)) :
    run s (transferVia sender recipient stops item quantity) =
      (transfer sender recipient item quantity).settle s := by
  induction stops generalizing sender s with
  | nil => simp [transferVia, run]
  | cons next rest ih =>
    rw [transferVia, run]
    simp only [ih, transfer_settle]
    split
    · simp only [Option.bind_some, ite_true]
      rw [ite_eq_left (by omega)]
      congr 1
      funext k
      by_cases h : (next,item) = k <;> simp [h]
    · rfl

-- Unread kinds require no arithmetic. Keep earlier exchanges in order so a
-- later lookup can fold over them without a call stack of stock functions.
private def deferred (base : Stock K) (paid : Array (Exchange K)) : Stock K := fun k =>
  paid.foldl (fun n e => n - amount e.costs k + amount e.outputs k) (base k)

private def runFrom (base : Stock K) (paid : Array (Exchange K)) :
    List (Exchange K) → Option (Stock K)
  | [] => some (deferred base paid)
  | e :: es =>
    if canPay e.costs (deferred base paid) then runFrom base (paid.push e) es
    else none

private theorem runFrom_eq (base : Stock K) (paid : Array (Exchange K)) (es : List (Exchange K)) :
    runFrom base paid es = run (deferred base paid) es := by
  induction es generalizing paid with
  | nil => rfl
  | cons e es ih =>
    rw [runFrom,run,settle,← canPay_eq]
    split
    · rw [ih,Option.bind_some]
      congr 1
      funext k
      exact Array.foldl_push
    · rfl

private def runDeferred (base : Stock K) (es : List (Exchange K)) := runFrom base #[] es

@[csimp] private theorem run_eq_deferred : @run = @runDeferred := by
  funext K inst base es
  have empty : deferred base #[] = base := by funext k; simp [deferred]
  rw [runDeferred,runFrom_eq,empty]

/-- Minimum initial stock for each kind. Earlier outputs can pay later costs. -/
def required : List (Exchange K) → Stock K
  | [] => fun _ => 0
  | e::es => fun k => amount e.costs k + (required es k - amount e.outputs k)

-- Fold the amounts for the requested kind, avoiding a chain of deferred stock lookups.
private def requiredTR (es : List (Exchange K)) : Stock K := fun k =>
  es.foldr (fun e n => amount e.costs k + (n - amount e.outputs k)) 0

@[csimp] private theorem required_eq : @required = @requiredTR := by
  funext K inst es k
  unfold requiredTR
  induction es with
  | nil => rfl
  | cons e es ih => simp only [required, List.foldr_cons, ih]

theorem run_iff (s : Stock K) (es : List (Exchange K)) :
    (run s es).isSome ↔ sufficient s (required es) := by
  induction es generalizing s with
  | nil => simp [run,sufficient,required]
  | cons e es ih =>
    rw [run,settle]
    split
    · rename_i paid
      rw [Option.bind_some,ih]
      unfold sufficient
      apply forall_congr'
      intro k
      have := (e.affordable_iff s).mp paid k
      simp only [required]
      omega
    · rename_i no
      rw [e.affordable_iff] at no
      simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
      exact fun h => no fun k => Nat.le_trans (Nat.le_add_right _ _) (h k)

private def countPaid (done : Nat) (s : Stock K) : List (Exchange K) → Nat × Option (Stock K)
  | [] => (done,some s)
  | e :: es =>
    match e.settle s with
    | none => (done,none)
    | some next => countPaid (done+1) next es

namespace Internal

private theorem lookup_erase (k j : K) (ne : j ≠ k) (saved : List (K × Nat)) :
    (saved.eraseP (fun p => k == p.1)).lookup j = saved.lookup j := by
  induction saved with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i,n⟩ := p
    by_cases h : k = i
    · subst i
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    · simp [List.lookup_cons,h,ih]

-- Move the changed kind to the front and drop its previous balance.
private def applyRows (op : Nat → Nat → Nat) (base : Stock K) (saved : List (K × Nat)) :
    List (K × Nat) → List (K × Nat)
  | [] => saved
  | (k,n) :: rows =>
    let next := (k, op (read base saved k) n) :: saved.eraseP (fun p => k == p.1)
    applyRows op base next rows

private theorem applyRows_eq (op : Nat → Nat → Nat) (zero : ∀ n, op n 0 = n)
    (add : ∀ n a b, op (op n a) b = op n (a+b))
    (base : Stock K) (saved rows : List (K × Nat)) (j : K) :
    read base (applyRows op base saved rows) j = op (read base saved j) (amount rows j) := by
  induction rows generalizing saved with
  | nil => simp [applyRows,amount,zero]
  | cons p rows ih =>
    obtain ⟨k,n⟩ := p
    rw [applyRows,ih]
    by_cases h : j = k
    · subst j
      simp [read,amount,add]
    · simp [read,amount,List.lookup_cons,beq_eq_false_iff_ne.mpr h,Ne.symm h,lookup_erase k j h]

/-- Apply a paid exchange to a flat list of balances. Each kind touched by a
recent transaction stays near the front, independent of the history length. -/
def applyPaid (base : Stock K) (saved : List (K × Nat)) (e : Exchange K) :=
  applyRows Nat.add base (applyRows Nat.sub base saved e.costs) e.outputs

theorem applyPaid_eq (base : Stock K) (saved : List (K × Nat)) (e : Exchange K)
    (paid : canPay e.costs (read base saved)) :
    e.settle (read base saved) = some (read base (applyPaid base saved e)) := by
  rw [settle,← canPay_eq,ite_eq_left paid]
  congr 1
  funext j
  unfold applyPaid
  rw [applyRows_eq Nat.add Nat.add_zero Nat.add_assoc,applyRows_eq Nat.sub Nat.sub_zero Nat.sub_sub]
  rfl

end Internal

private def countFrom (base : Stock K) (done : Nat) (saved : List (K × Nat)) :
    List (Exchange K) → Nat × Option (Stock K)
  | [] => (done,some (Internal.read base saved))
  | e :: es =>
    if canPay e.costs (Internal.read base saved) then
      countFrom base (done+1) (Internal.applyPaid base saved e) es
    else (done,none)

private theorem countFrom_eq (base : Stock K) (done : Nat) (saved : List (K × Nat))
    (es : List (Exchange K)) :
    countFrom base done saved es = countPaid done (Internal.read base saved) es := by
  induction es generalizing done saved with
  | nil => rfl
  | cons e es ih =>
    rw [countFrom,countPaid]
    split
    · rename_i paid
      rw [Internal.applyPaid_eq _ _ e paid]
      exact ih _ _
    · rename_i unpaid
      simp [settle,← canPay_eq,unpaid]

private def countFlat (done : Nat) (s : Stock K) (es : List (Exchange K)) :=
  countFrom s done [] es

@[csimp] private theorem countPaid_eq : @countPaid = @countFlat := by
  funext K inst done s es
  exact (countFrom_eq s done [] es).symm

/-- Number of exchanges paid before the first shortfall. -/
def affordablePrefix (s : Stock K) (es : List (Exchange K)) : Nat :=
  (countPaid 0 s es).1

private theorem countPaid_iff (done : Nat) (s : Stock K) (es : List (Exchange K)) (n : Nat) :
    done + n ≤ (countPaid done s es).1 ↔ n ≤ es.length ∧ (run s (es.take n)).isSome := by
  induction es generalizing done s n with
  | nil => simp [countPaid,run]; omega
  | cons e es ih =>
    rw [countPaid]
    cases h : e.settle s with
    | none => cases n <;> simp [run,h] <;> omega
    | some next =>
      cases n with
      | zero =>
        have paid := (ih (done+1) next 0).mpr (by simp [run])
        simp [run]
        omega
      | succ n =>
        rw [show done + (n+1) = done+1+n by omega,ih]
        simp [run,h]

theorem affordablePrefix_iff (s : Stock K) (es : List (Exchange K)) (n : Nat) :
    n ≤ affordablePrefix s es ↔ n ≤ es.length ∧ sufficient s (required (es.take n)) := by
  simpa only [affordablePrefix,Nat.zero_add,run_iff] using countPaid_iff 0 s es n

/-- Settle in order, returning the final stock or the zero-based index of
the first unpaid exchange. Compiled code shares one hash map of balances across all steps. -/
def runChecked [Hashable K] (stock : Stock K) (es : List (Exchange K)) : Except Nat (Stock K) :=
  let (paid, out) := countPaid 0 stock es
  match out with
  | some final => .ok final
  | none => .error paid

private theorem countPaid_succ (done : Nat) (s : Stock K) (es : List (Exchange K)) :
    countPaid (done+1) s es = ((countPaid done s es).1 + 1, (countPaid done s es).2) := by
  induction es generalizing done s with
  | nil => rfl
  | cons e es ih =>
    simp only [countPaid]
    cases e.settle s with
    | none => rfl
    | some next => exact ih (done+1) next

/-- The head exchange fails at index zero. A paid head shifts later failures by one. -/
theorem runChecked_cons [Hashable K] (s : Stock K) (e : Exchange K) (es : List (Exchange K)) :
    runChecked s (e :: es) = match e.settle s with
      | none => .error 0
      | some next => (runChecked next es).mapError Nat.succ := by
  unfold runChecked
  rw [countPaid]
  cases e.settle s with
  | none => rfl
  | some next =>
    simp only [countPaid_succ 0]
    generalize countPaid 0 next es = result
    obtain ⟨i,_|out⟩ := result <;> rfl

/-- Report the first failing index in the combined list, even when paying in batches. -/
theorem runChecked_append [Hashable K] (s : Stock K) (xs ys : List (Exchange K)) :
    runChecked s (xs ++ ys) = (runChecked s xs).bind fun next =>
      (runChecked next ys).mapError (xs.length + ·) := by
  induction xs generalizing s with
  | nil =>
    change runChecked s ys = (runChecked s ys).mapError (0 + ·)
    cases runChecked s ys <;> simp [Except.mapError]
  | cons e xs ih =>
    rw [List.cons_append, runChecked_cons, runChecked_cons]
    cases e.settle s with
    | none => rfl
    | some next =>
      simp only [ih, List.length_cons]
      cases runChecked next xs with
      | error => rfl
      | ok mid =>
        simp only [Except.bind, Except.mapError]
        cases runChecked mid ys <;> simp <;> omega

private def runShared [Hashable K] (base : Stock K) (balances : Balances K) (index : Nat) :
    List (Exchange K) → Except Nat (Stock K)
  | [] => .ok (readStock base balances)
  | e :: rest =>
    match e.settleInto base balances with
    | none => .error index
    | some next => runShared base next (index+1) rest

private theorem runShared_eq [Hashable K] (base : Stock K) (balances : Balances K) (index : Nat)
    (es : List (Exchange K)) :
    runShared base balances index es =
      (runChecked (readStock base balances) es).mapError (index + ·) := by
  induction es generalizing balances index with
  | nil => rfl
  | cons e es ih =>
    rw [runShared, runChecked_cons, ← settleInto_eq]
    cases e.settleInto base balances with
    | none => simp [Except.mapError]
    | some next =>
      simp only [Option.map_some, ih]
      cases runChecked (readStock base next) es <;> simp [Except.mapError] <;> omega

private def runFast [Hashable K] (stock : Stock K) (es : List (Exchange K)) : Except Nat (Stock K) :=
  runShared stock ∅ 0 es

@[csimp] private theorem runChecked_fast : @runChecked = @runFast := by
  funext K _ _ stock es
  rw [runFast,runShared_eq,readStock_empty]
  cases runChecked stock es <;> simp [Except.mapError]

private theorem countPaid_run (done : Nat) (s : Stock K) (es : List (Exchange K)) :
    (countPaid done s es).2 = run s es := by
  induction es generalizing done s with
  | nil => rfl
  | cons e es ih =>
    rw [countPaid,run]
    cases e.settle s with
    | none => rfl
    | some next => exact ih (done+1) next

/-- A checked run returns the same stock as ordinary settlement. On failure,
the number of paid exchanges is the index of the first unpaid exchange. -/
theorem runChecked_eq [Hashable K] (stock : Stock K) (es : List (Exchange K)) :
    runChecked stock es = match run stock es with
      | some out => .ok out
      | none => .error (affordablePrefix stock es) := by
  rw [← countPaid_run 0 stock es]
  unfold runChecked affordablePrefix
  generalize countPaid 0 stock es = result
  obtain ⟨n,_|out⟩ := result <;> rfl

theorem runChecked_toOption [Hashable K] (stock : Stock K) (es : List (Exchange K)) :
    (runChecked stock es).toOption = run stock es := by
  rw [runChecked_eq]
  cases run stock es <;> rfl

theorem runChecked_error [Hashable K] {stock : Stock K} {failed : Nat} {es : List (Exchange K)}
    (bad : runChecked stock es = .error failed) :
    failed < es.length ∧ (run stock (es.take failed)).isSome ∧
      run stock (es.take (failed+1)) = none := by
  rw [runChecked_eq] at bad
  cases unpaid : run stock es with
  | some out => simp [unpaid] at bad
  | none =>
    simp [unpaid] at bad
    have spec (n : Nat) : n ≤ failed ↔ n ≤ es.length ∧ (run stock (es.take n)).isSome := by
      rw [← bad, affordablePrefix_iff, run_iff]
    obtain ⟨le, ok⟩ := (spec failed).mp (Nat.le_refl _)
    have lt : failed < es.length := by
      apply Nat.lt_of_le_of_ne le
      intro eq
      simp [eq, unpaid] at ok
    refine ⟨lt, ok, ?_⟩
    have last := mt (spec (failed+1)).mpr (Nat.not_succ_le_self _)
    simpa [show failed + 1 ≤ es.length from lt] using last

theorem run_append (s : Stock K) (xs ys : List (Exchange K)) :
    run s (xs ++ ys) = (run s xs).bind (fun next => run next ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases step : x.settle s <;> simp [run,step,ih]

/-- Extra stock survives the same exchanges unchanged. -/
theorem run_add {s out : Stock K} {es : List (Exchange K)} (h : run s es = some out)
    (extra : Stock K) :
    run (fun k => s k + extra k) es = some (fun k => out k + extra k) := by
  induction es generalizing s with
  | nil => simp [run] at h; subst out; rfl
  | cons e es ih =>
    rw [run,settle] at h ⊢
    split at h
    · rename_i paid
      rw [ite_eq_left ((e.affordable_iff _).mpr (fun k =>
        Nat.le_trans ((e.affordable_iff s).mp paid k) (Nat.le_add_right _ _))),Option.bind_some]
      rw [Option.bind_some] at h
      have eq : (fun k => s k + extra k - amount e.costs k + amount e.outputs k) =
          (fun k => s k - amount e.costs k + amount e.outputs k + extra k) := by
        funext k
        have := (e.affordable_iff s).mp paid k
        omega
      rw [eq]
      exact ih h
    · contradiction

theorem unchanged {s out : Stock K} {steps : List (Exchange K)} {k : K}
    (h : run s steps = some out) (outside : k ∉ kinds steps) : out k = s k := by
  induction steps generalizing s with
  | nil => simp [run] at h; rw [h]
  | cons e es ih =>
    cases first : e.settle s with
    | none => simp [run,first] at h
    | some next =>
      simp [run,first] at h
      simp only [kinds,List.flatMap_cons,List.mem_eraseDups,List.mem_append,
        List.mem_map,not_or] at outside
      have c : amount e.costs k = 0 :=
        amount_absent fun x hx eq => outside.1 ⟨x,.inl hx,eq⟩
      have o : amount e.outputs k = 0 :=
        amount_absent fun x hx eq => outside.1 ⟨x,.inr hx,eq⟩
      rw [ih h (by simpa only [kinds,List.mem_eraseDups] using outside.2)]
      simpa [c,o] using e.balance _ _ first k

/-- Missing opening stock for the entire sequence, in order of first cost.
Each kind appears at most once. An output can pay for later steps only. -/
def openingShortfalls (s : Stock K) (steps : List (Exchange K)) : List (K × Nat) :=
  let keys := ((steps.flatMap Exchange.costs).map Prod.fst).eraseDups
  (keys.map fun k => (k, required steps k - s k)).filter (fun p => 0 < p.2)

private theorem required_absent (steps : List (Exchange K)) (k : K)
    (h : k ∉ (steps.flatMap Exchange.costs).map Prod.fst) : required steps k = 0 := by
  induction steps with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.map_append,List.mem_append,not_or] at h
    have eq : amount e.costs k = 0 :=
      amount_absent fun x hx he => h.1 (List.mem_map.mpr ⟨x,hx,he⟩)
    simp [required,eq,ih h.2]

theorem mem_openingShortfalls (s : Stock K) (steps : List (Exchange K)) (k : K) (n : Nat) :
    (k,n) ∈ openingShortfalls s steps ↔ 0 < n ∧ s k + n = required steps k := by
  simp only [openingShortfalls,List.mem_filter,List.mem_map,List.mem_eraseDups,
    Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,_,rfl,rfl⟩,pos⟩
    omega
  · intro h
    refine ⟨⟨k,?_,rfl,by omega⟩,h.1⟩
    apply Classical.byContradiction
    intro absent
    have := required_absent steps k (by simpa only [List.mem_map] using absent)
    omega

theorem openingShortfalls_nodup (s : Stock K) (steps : List (Exchange K)) :
    ((openingShortfalls s steps).map Prod.fst).Nodup := by
  apply List.Nodup.sublist (List.filter_sublist.map _)
  simp only [List.map_map,Function.comp_def,List.map_id_fun']
  exact eraseDups_nodup _

theorem openingShortfalls_nil_iff (s : Stock K) (steps : List (Exchange K)) :
    openingShortfalls s steps = [] ↔ (run s steps).isSome := by
  rw [run_iff]
  constructor
  · intro empty k
    by_cases le : required steps k ≤ s k
    · exact le
    have h := (mem_openingShortfalls s steps k (required steps k - s k)).mpr (by omega)
    simp [empty] at h
  · intro enough
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨k,n⟩ mem
    have := (mem_openingShortfalls s steps k n).mp mem
    specialize enough k
    omega

end Gamelib.Exchange
