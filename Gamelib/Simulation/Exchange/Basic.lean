import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Resources

/-! Settle one exchange, move items between owners and name the kinds that are short. For ordered exchanges use `Exchange.Sequence`. -/

namespace Gamelib

/-- Costs must be affordable before outputs are credited. -/
structure Exchange (Kind : Type) where
  costs : List (Kind × Nat)
  outputs : List (Kind × Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Exchange
variable {K : Type} [DecidableEq K]

def amount (entries : List (K × Nat)) (k : K) : Nat :=
  ((entries.filter (fun e => e.1 == k)).map Prod.snd).sum

-- Sum matching rows in one pass without allocating a filtered list.
private def amountTR (entries : @& List (K × Nat)) (k : K) : Nat :=
  entries.foldl (fun acc e => if e.1 == k then acc + e.2 else acc) 0

@[csimp] private theorem amount_eq : @amount = @amountTR := by
  funext K inst entries k
  have loop (acc : Nat) :
      entries.foldl (fun acc e => if e.1 == k then acc + e.2 else acc) acc =
        acc + amount entries k := by
    induction entries generalizing acc with
    | nil => simp [amount]
    | cons e es ih =>
      rw [List.foldl_cons, ih]
      by_cases h : e.1 = k <;> simp [amount,h,Nat.add_assoc]
  simpa [amountTR] using (loop 0).symm

-- Stop at the first failed debit. Previously checked kinds need no second scan.
private def paidKinds (enough : K → Bool) (seen : List K) : List (K × Nat) → Option (List K)
  | [] => some seen
  | (k,_) :: rest =>
    if k ∈ seen then paidKinds enough seen rest
    else if enough k then paidKinds enough (k :: seen) rest
    else none

/-- Compare the combined costs of each kind with the opening stock.
An exchange cannot pay its own costs with its outputs. -/
def canPay (costs : List (K × Nat)) (s : Stock K) : Bool :=
  (paidKinds (fun k => amount costs k ≤ s k) [] costs).isSome

theorem canPay_eq (costs : List (K × Nat)) (s : Stock K) :
    canPay costs s = costs.all (fun x => amount costs x.1 ≤ s x.1) := by
  have loop (enough : K → Bool) (xs : List (K × Nat)) (seen : List K)
      (ok : ∀ k ∈ seen, enough k) :
      (paidKinds enough seen xs).isSome = xs.all (fun x => enough x.1) := by
    induction xs generalizing seen with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨k,n⟩ := x
      by_cases known : k ∈ seen
      · simp [paidKinds, known, ok k known, ih seen ok]
      · cases h : enough k with
        | false => simp [paidKinds, known, h]
        | true =>
          have next : ∀ j ∈ k :: seen, enough j := List.forall_mem_cons.mpr ⟨h,ok⟩
          simp [paidKinds, known, h, ih _ next]
  exact loop (fun k => amount costs k ≤ s k) costs [] (by simp)

/-- Debit all costs from the opening stock and credit the outputs. Return `none` if a kind is short. Compiled code calculates the changed balances once,
so later reads and long sequences do not repeat the settlement. -/
def settle (e : Exchange K) (s : Stock K) : Option (Stock K) :=
  if e.costs.all (fun x => amount e.costs x.1 ≤ s x.1)
  then some (fun k => s k - amount e.costs k + amount e.outputs k)
  else none

theorem affordable_iff (e : Exchange K) (s : Stock K) :
    e.costs.all (fun x => amount e.costs x.1 ≤ s x.1) ↔ ∀ k, amount e.costs k ≤ s k := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro affordable k
    by_cases present : ∃ x ∈ e.costs, x.1 = k
    · obtain ⟨x,hx,rfl⟩ := present
      exact affordable x hx
    · have empty : e.costs.filter (fun x => x.1 == k) = [] := by
        simp [List.filter_eq_nil_iff] at *
        rintro _ b hb rfl
        exact present b hb
      simp [amount,empty]
  · exact fun h x _ => h x.1

theorem canPay_iff (costs : List (K × Nat)) (s : Stock K) :
    canPay costs s ↔ sufficient s (amount costs) := by
  rw [canPay_eq]
  exact (Exchange.mk costs []).affordable_iff s

/-- Read the most recent balances, falling back directly to the opening stock. Repeated charges for the same kind
can read the previous result without replaying earlier settlements. -/
def Internal.read (s : Stock K) (saved : List (K × Nat)) : Stock K :=
  fun k => match saved.lookup k with
    | some value => value
    | none => s k

private theorem cacheBalances_eq (keys : List K) (s : Stock K) :
    Internal.read s (keys.map fun k => (k,s k)) = s := by
  funext k
  unfold Internal.read
  split
  · rename_i v eq
    obtain ⟨left,right,parts,_⟩ := List.lookup_eq_some_iff.mp eq
    have member : (k,v) ∈ keys.map (fun x => (x,s x)) := by rw [parts]; simp
    obtain ⟨x,_,same⟩ := List.mem_map.mp member
    cases same
    rfl
  · rfl

-- Extend the paid kinds with any kinds appearing only in the outputs.
private def addOutputs (seen : List K) (outputs : List (K × Nat)) :=
  outputs.foldl (fun ks x => if x.1 ∈ ks then ks else x.1 :: ks) seen

private def settleTR (e : Exchange K) (s : Stock K) : Option (Stock K) := do
  let paid ← paidKinds (fun k => amount e.costs k ≤ s k) [] e.costs
  let next := fun k => s k - amount e.costs k + amount e.outputs k
  let keys := (addOutputs paid e.outputs).reverse
  return Internal.read next (keys.map fun k => (k,next k))

@[csimp] private theorem settle_eq : @settle = @settleTR := by
  funext K inst e s
  unfold settleTR settle
  rw [← canPay_eq, canPay]
  cases paidKinds (fun k => decide (amount e.costs k ≤ s k)) [] e.costs <;>
    simp [-List.map_reverse, cacheBalances_eq]

theorem balance (e : Exchange K) (s out : Stock K) (h : e.settle s = some out) (k : K) :
    out k + amount e.costs k = s k + amount e.outputs k := by
  unfold settle at h
  split at h
  · rename_i affordable
    have enough := (e.affordable_iff s).mp affordable k
    cases Option.some.inj h
    dsimp
    omega
  · contradiction

/-- Debit the sender before crediting the same quantity to the recipient.
A self-transfer still requires the sender to hold the items. -/
def transfer {I : Type} (sender recipient : I) (item : K) (quantity : Nat) :
    Exchange (I × K) :=
  ⟨[((sender,item),quantity)],[((recipient,item),quantity)]⟩

theorem transfer_settle {I : Type} [DecidableEq I] (sender recipient : I)
    (item : K) (quantity : Nat) (s : Stock (I × K)) :
    (transfer sender recipient item quantity).settle s =
      if quantity ≤ s (sender,item) then
        some (fun key => s key - (if (sender,item) = key then quantity else 0) +
          (if (recipient,item) = key then quantity else 0))
      else none := by
  simp [transfer,settle,amount]
  split
  · congr 1
    funext key
    by_cases a : (sender,item) = key <;> by_cases b : (recipient,item) = key <;>
      simp [a,b]
  · rfl

/-- A successful transfer preserves the combined count of the item at both
endpoints. If both endpoints are the same, both sums count that owner twice. -/
theorem transfer_total {I : Type} [DecidableEq I] {sender recipient : I}
    {item : K} {quantity : Nat} {s out : Stock (I × K)}
    (ok : (transfer sender recipient item quantity).settle s = some out) :
    out (sender,item) + out (recipient,item) = s (sender,item) + s (recipient,item) := by
  have debit := balance _ _ _ ok (sender,item)
  have credit := balance _ _ _ ok (recipient,item)
  by_cases same : sender = recipient
  · subst recipient
    simp [transfer, amount] at debit
    rw [debit]
  · simp [transfer, amount, same, Ne.symm same] at debit credit
    omega

/-- A successful transfer leaves every other owner and item pair unchanged. -/
theorem transfer_other {I : Type} [DecidableEq I] {sender recipient : I}
    {item : K} {quantity : Nat} {s out : Stock (I × K)}
    (ok : (transfer sender recipient item quantity).settle s = some out)
    (k : I × K) (src : (sender,item) ≠ k) (dst : (recipient,item) ≠ k) :
    out k = s k := by
  simpa [transfer, amount, src, dst] using balance _ _ _ ok k

/-- All kinds mentioned by costs or outputs, including zero entries. -/
def kinds (rules : List (Exchange K)) :=
  (rules.flatMap fun e => (e.costs ++ e.outputs).map Prod.fst).eraseDups

theorem amount_absent {entries : List (K × Nat)} {k : K}
    (h : ∀ x ∈ entries, x.1 ≠ k) : amount entries k = 0 := by
  have empty : entries.filter (fun x => x.1 == k) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa using h)
  simp [amount,empty]

/-- Missing units in first cost order. Combine repeated costs before comparing
them with stock. Outputs cannot fund the same exchange. -/
def shortfalls (e : Exchange K) (s : Stock K) : List (K × Nat) :=
  let keys := (e.costs.map Prod.fst).eraseDups
  (keys.filter fun k => s k < amount e.costs k).map fun k => (k, amount e.costs k - s k)

theorem mem_shortfalls (e : Exchange K) (s : Stock K) (k : K) (n : Nat) :
    (k,n) ∈ e.shortfalls s ↔ 0 < n ∧ s k + n = amount e.costs k := by
  simp only [shortfalls,List.mem_map,List.mem_filter,List.mem_eraseDups,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨_,lt⟩,rfl,rfl⟩
    omega
  · intro h
    refine ⟨k,⟨?_,by omega⟩,rfl,by omega⟩
    apply Classical.byContradiction
    intro absent
    simp only [not_exists,not_and] at absent
    have := amount_absent absent
    omega

theorem shortfalls_nodup (e : Exchange K) (s : Stock K) :
    ((e.shortfalls s).map Prod.fst).Nodup := by
  simp only [shortfalls,List.map_map,Function.comp_def,List.map_id_fun']
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

theorem shortfalls_nil_iff (e : Exchange K) (s : Stock K) :
    e.shortfalls s = [] ↔ ∃ out, e.settle s = some out := by
  have eq : e.shortfalls s = [] ↔ ∀ k, amount e.costs k ≤ s k := by
    constructor
    · intro empty k
      by_cases le : amount e.costs k ≤ s k
      · exact le
      have mem := (e.mem_shortfalls s k (amount e.costs k - s k)).mpr (by omega)
      simp [empty] at mem
    · intro enough
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨k,n⟩ mem
      have := (e.mem_shortfalls s k n).mp mem
      specialize enough k
      omega
  rw [eq,← e.affordable_iff s]
  unfold settle
  split <;> simp_all <;> assumption

end Exchange
end Gamelib
