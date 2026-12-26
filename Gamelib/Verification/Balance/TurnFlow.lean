import Init.Data.List.Lemmas
import Init.Omega

/-! Bound the moves of a turn that uses many resources, such as mana, cards in the hand, units, cards in the grave and waiting effects. `TurnPlay` does the same for energy and cards only. A move
can also have a limit for each turn. If no bound is found, name a small set of moves that can feed each other. -/

namespace Gamelib

/-- One kind of move. It takes at least `takes` and gives at most `gives` of each resource. `limit` is the most uses in one turn, and `none` sets no limit. Resources are numbers from zero on. -/
structure TurnFlow where
  name : String
  takes : List (Nat × Nat) := []
  gives : List (Nat × Nat) := []
  limit : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

namespace TurnFlow

/-- The amount of a resource in a list. Entries for the same resource add up. -/
def amount (l : List (Nat × Nat)) (i : Nat) : Nat := (l.map fun x => if x.1 = i then x.2 else 0).sum

/-- A pool gives the amount of each resource. -/
abbrev Pool := Nat → Nat

/-- One move with `size` resources. It is possible if the pool holds all that the move takes. -/
def play? (size : Nat) (p : Pool) (t : TurnFlow) : Option Pool :=
  if ∀ i ∈ List.range size, amount t.takes i ≤ p i then some fun i => p i - amount t.takes i + amount t.gives i else none

/-- Moves by their position in `all`. -/
def run? (size : Nat) (all : Array TurnFlow) : Pool → List Nat → Option Pool
  | p,[] => some p
  | p,k :: l => (all[k]?).bind fun t => (play? size p t).bind (run? size all · l)

/-- The sum of all resources with their weights. -/
def worth (size : Nat) (w p : Pool) : Nat := ((List.range size).map fun i => w i * p i).sum

/-- How far a move fails to lower the worth by one point. Zero is good. -/
def lift (size : Nat) (w : Pool) (t : TurnFlow) : Nat := (worth size w (amount t.gives) + 1) - worth size w (amount t.takes)

private theorem sum_move (l : List Nat) (w p a b : Pool) (h : ∀ i ∈ l, a i ≤ p i) :
    (l.map fun i => w i * (p i - a i + b i)).sum + (l.map fun i => w i * a i).sum = (l.map fun i => w i * p i).sum + (l.map fun i => w i * b i).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := ih fun i m => h i (by simp [m])
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (h x (by simp))
    have e : p x - a x = c := by omega
    have f : w x * p x = w x * a x + w x * c := by rw [hc,Nat.mul_add]
    simp only [List.map_cons,List.sum_cons,e,f,Nat.mul_add] at this ⊢
    omega

private theorem play_bound {size : Nat} {w p q : Pool} {t : TurnFlow} (h : play? size p t = some q) : worth size w q + 1 ≤ worth size w p + lift size w t := by
  unfold play? at h
  split at h
  · rename_i can
    cases h
    have := sum_move (List.range size) w p (amount t.takes) (amount t.gives) can
    simp only [worth,lift] at this ⊢
    omega
  · cases h

theorem run_bound {size : Nat} {all : Array TurnFlow} (w : Pool) {p q : Pool} {l : List Nat} (h : run? size all p l = some q) :
    l.length + worth size w q ≤ worth size w p + (l.map fun k => lift size w (all.getD k default)).sum := by
  induction l generalizing p with
  | nil => cases h; simp
  | cons k l ih =>
    simp only [run?,Option.bind_eq_some_iff] at h
    obtain ⟨t,known,r,step,rest⟩ := h
    have tail := ih rest
    have head := play_bound (w := w) step
    have e : all.getD k default = t := by simp [known]
    simp only [List.length_cons,List.map_cons,List.sum_cons,e]
    omega

/-- The most moves of a turn that starts with `p`, if each move without a limit lowers the worth. -/
def most (size : Nat) (w p : Pool) (all : Array TurnFlow) : Option Nat :=
  if (List.range all.size).all fun k => let t := all.getD k default; t.limit.isSome || lift size w t = 0 then
    some (worth size w p + ((List.range all.size).map fun k => let t := all.getD k default; t.limit.getD 0 * lift size w t).sum) else none

private theorem sum_add (l : List Nat) (f g : Nat → Nat) : (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_zero (l : List Nat) : (l.map fun _ => 0).sum = 0 := by induction l <;> simp_all

private theorem sum_single (n k v : Nat) (h : k < n) : ((List.range n).map fun i => if i = k then v else 0).sum = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases e : k = n
    · subst e
      have : ((List.range k).map fun i => if i = k then v else 0).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) fun i m => ite_eq_right (Nat.ne_of_lt (List.mem_range.mp m)),sum_zero]
      simp [this]
    · rw [ih (by omega)]; simp [Ne.symm e]

private theorem sum_count (n : Nat) (f : Nat → Nat) (l : List Nat) (h : ∀ k ∈ l, k < n) :
    (l.map f).sum = ((List.range n).map fun i => l.count i * f i).sum := by
  induction l with
  | nil => simp [sum_zero]
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,ih fun i m => h i (by simp [m]),← sum_single n k (f k) (h k (by simp)),← sum_add]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases e : i = k
    · subst e; simp [Nat.add_mul,Nat.add_comm]
    · simp [e,Ne.symm e]

private theorem sum_le (l : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := ih fun i m => h i (by simp [m])
    have := h x (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem run_known {size : Nat} {all : Array TurnFlow} {p q : Pool} {l : List Nat} (h : run? size all p l = some q) : ∀ k ∈ l, k < all.size := by
  induction l generalizing p with
  | nil => simp
  | cons k l ih =>
    simp only [run?,Option.bind_eq_some_iff] at h
    obtain ⟨t,known,r,_,rest⟩ := h
    intro i m
    rcases List.mem_cons.mp m with rfl | m
    · exact (Array.getElem?_eq_some_iff.mp known).1
    · exact ih rest i m

/-- No order of moves passes the bound, if each move keeps its limit. -/
theorem most_sound {size : Nat} {w p q : Pool} {all : Array TurnFlow} {l : List Nat} {n : Nat} (h : most size w p all = some n)
    (limits : ∀ k ∈ l, ∀ m, (all.getD k default).limit = some m → l.count k ≤ m) (run : run? size all p l = some q) : l.length ≤ n := by
  unfold most at h
  split at h
  · rename_i ok
    cases h
    have ok := List.all_eq_true.mp ok
    have known := run_known run
    have a := run_bound w run
    have b := sum_count all.size (fun k => lift size w (all.getD k default)) l known
    have c := sum_le (List.range all.size) (fun i => l.count i * lift size w (all.getD i default)) (fun k => (all.getD k default).limit.getD 0 * lift size w (all.getD k default)) (by
      intro k m
      by_cases used : k ∈ l
      · have := ok k m
        cases e : (all.getD k default).limit with
        | some x => exact Nat.mul_le_mul_right _ (limits k used x e)
        | none => 
          have z : lift size w (all.getD k default) = 0 := of_decide_eq_true (((Bool.or_eq_true _ _).mp this).resolve_left (by rw [e]; simp))
          rw [z]; simp
      · simp [List.count_eq_zero.mpr used])
    dsimp only at b c ⊢
    omega
  · cases h

/-! ## Search -/

/-- Search for weights with which each move without a limit lowers the worth. Each round raises the weights of what a bad move takes and lowers the weights of what it gives. The answer is
`none` if `rounds` rounds do not find weights, and this proves nothing. Check the answer with `most`. -/
def weights? (size : Nat) (all : Array TurnFlow) (rounds : Nat := 40000) : Option (Array Nat) := Id.run do
  let free := all.filter (·.limit.isNone)
  let mut w : Array Int := Array.replicate size 0
  for _ in [0:rounds] do
    let mut calm := true
    for t in free do
      let sum (l : List (Nat × Nat)) : Int := (l.map fun (i,n) => w.getD i 0 * n).sum
      if sum t.takes ≤ sum t.gives then
        calm := false
        for (i,n) in t.takes do w := w.modify i (· + n)
        for (i,n) in t.gives do w := w.modify i fun x => max 0 (x - n)
    if calm then return some (w.map Int.toNat)
  return none

/-- The bound with the weights of `weights?`. `start` lists the resources at the start of the turn. -/
def bound? (size : Nat) (start : List (Nat × Nat)) (all : Array TurnFlow) (rounds : Nat := 40000) : Option Nat := do
  let w ← weights? size all rounds
  most size (w.getD · 0) (amount start) all

/-- A small set of moves for which the search finds no bound, although it finds one without any single move of the set. They are suspects: a real turn must also find each
card again. The list is empty if a bound exists. -/
def suspects (size : Nat) (all : Array TurnFlow) (rounds : Nat := 40000) : List String :=
  if (weights? size all rounds).isSome then [] else
  let free := all.toList.filter (·.limit.isNone)
  (free.foldl (fun (l : List TurnFlow) t => let rest := l.filter (· != t); if (weights? size rest.toArray rounds).isNone then rest else l) free).map (·.name)

end TurnFlow
end Gamelib
