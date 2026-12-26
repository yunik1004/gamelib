/-! Accumulate exact totals without building a list of intermediate values, and compare totals of natural numbers over one list. -/

namespace Gamelib

variable {A B : Type} [Zero B] [Add B]

/-- Sum one contribution per entry, including duplicates. The empty total is zero.
Compiled code adds the values from left to right in one pass. -/
def sumBy [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) : B := (xs.map value).sum

@[simp] theorem sumBy_eq [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) :
    sumBy value xs = (xs.map value).sum := rfl

@[inline] private def sumByTR [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) :=
  xs.foldl (fun total x => total + value x) 0

@[csimp] private theorem sumBy_fast : @sumBy = @sumByTR := by
  funext A B zero add assoc unit value xs
  rw [sumBy,List.sum_eq_foldl,List.foldl_map]
  rfl

theorem sum_map_zero (xs : List A) : (xs.map fun _ => (0 : Nat)).sum = 0 := by induction xs <;> simp_all

theorem sum_map_add (xs : List A) (f g : A → Nat) : (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_map_le (xs : List A) {f g : A → Nat} (le : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le x List.mem_cons_self) (ih fun y h => le y (List.mem_cons_of_mem _ h))

end Gamelib
