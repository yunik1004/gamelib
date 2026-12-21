/-! Take a limited number of eligible rows from a queue. Keep both lists in input order. -/

namespace Gamelib

variable {α : Type} (ready : α → Bool)

private def collectReady : Nat → List α → List α → List α → List α × List α
  | 0, xs, yes, no => (yes.reverse, no.reverseAux xs)
  | _+1, [], yes, no => (yes.reverse, no.reverse)
  | n+1, x::xs, yes, no =>
    if ready x then collectReady n xs (x::yes) no
    else collectReady (n+1) xs yes (x::no)

/-- Return up to `limit` ready rows and the remaining queue.
Keep the order in each list. Count repeated entries separately.
Stop testing rows when the quota is full. -/
def extractReady (limit : Nat) (rows : List α) : List α × List α :=
  collectReady ready limit rows [] []

private theorem collectReady_eq (n : Nat) (xs yes no : List α) :
    collectReady ready n xs yes no =
      (yes.reverse ++ (extractReady ready n xs).1, no.reverse ++ (extractReady ready n xs).2) := by
  induction xs generalizing n yes no with
  | nil => cases n <;> simp [extractReady,collectReady,List.reverseAux_eq]
  | cons x xs ih =>
    cases n with
    | zero => simp [extractReady,collectReady,List.reverseAux_eq]
    | succ n =>
      cases h : ready x <;>
        simp only [extractReady,collectReady,h,↓reduceIte,Bool.false_eq_true] <;>
        simp [ih]

@[simp] theorem extractReady_zero (xs : List α) : extractReady ready 0 xs = ([],xs) := by
  cases xs <;> rfl

@[simp] theorem extractReady_nil (n : Nat) : extractReady ready n [] = ([],[]) := by
  cases n <;> rfl

/-- Use one slot for a ready head. Otherwise keep the head and all available slots. -/
theorem extractReady_cons (n : Nat) (x : α) (xs : List α) :
    extractReady ready (n+1) (x::xs) =
      if ready x then
        let r := extractReady ready n xs
        (x::r.1,r.2)
      else
        let r := extractReady ready (n+1) xs
        (r.1,x::r.2) := by
  unfold extractReady
  rw [collectReady]
  split <;> rw [collectReady_eq] <;> simp [extractReady]

/-- The selected rows form the requested prefix of the filtered input. -/
theorem extractReady_fst (n : Nat) (xs : List α) :
    (extractReady ready n xs).1 = (xs.filter ready).take n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n => cases h : ready x <;> simp [extractReady_cons,h,ih]

/-- Rows left in the queue retain their order. -/
theorem extractReady_sublist (n : Nat) (xs : List α) :
    (extractReady ready n xs).2.Sublist xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [extractReady_cons]
      split
      · exact (ih n).cons x
      · exact (ih (n+1)).cons_cons x

/-- The two outputs contain every input occurrence exactly once. -/
theorem extractReady_perm (n : Nat) (xs : List α) :
    ((extractReady ready n xs).1 ++ (extractReady ready n xs).2).Perm xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [extractReady_cons]
      split
      · exact (ih n).cons x
      · exact List.perm_middle.trans ((ih (n+1)).cons x)

end Gamelib
