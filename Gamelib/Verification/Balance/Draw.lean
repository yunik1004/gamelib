import Gamelib.Verification.Balance.Lab

/-! Draw entries of a list by their weights, one entry or several at different positions: weather, tiles, offers, treasure. -/

namespace Gamelib.Lab

private def Dice.walk {A : Type} : List (A × Nat) → Nat → Option A
  | [],_ => none
  | (a,w) :: rest,n => if n < w then some a else walk rest (n-w)

private theorem Dice.walk_mem {A : Type} (l : List (A × Nat)) (n : Nat) {a : A} (h : walk l n = some a) : ∃ w, (a,w) ∈ l ∧ 0 < w := by
  induction l generalizing n with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨b,w⟩ := x
    simp only [walk] at h
    split at h
    · cases h; exact ⟨w,by simp,by omega⟩
    · obtain ⟨v,mem,pos⟩ := ih _ h
      exact ⟨v,by simp [mem],pos⟩

/-- Take one entry. An entry with the weight two comes twice as often as an entry with the weight one. Without a positive weight the answer is `none`. -/
def Dice.pick {A : Type} (d : Dice) (l : List (A × Nat)) : Option A × Dice :=
  let (n,d) := d.roll (l.map (·.2)).sum
  (walk l n,d)

/-- The entry is in the list and has a positive weight. -/
theorem Dice.pick_mem {A : Type} {d : Dice} {l : List (A × Nat)} {a : A} (h : (d.pick l).1 = some a) : ∃ w, (a,w) ∈ l ∧ 0 < w :=
  walk_mem l _ h

/-- Take up to `count` entries at different positions of the list, one after another. The answer is shorter if fewer entries have a positive weight. -/
def Dice.several {A : Type} (d : Dice) (l : List (A × Nat)) : Nat → List A × Dice
  | 0 => ([],d)
  | count+1 =>
    let (i,d) := d.pick (l.zipIdx.map fun ((_,w),i) => (i,w))
    match i.bind fun i => (l[i]?).map (i,·) with
    | none => ([],d)
    | some (i,(a,_)) =>
      let (rest,d) := d.several (l.eraseIdx i) count
      (a :: rest,d)

theorem Dice.several_length {A : Type} (d : Dice) (l : List (A × Nat)) (count : Nat) : (d.several l count).1.length ≤ count := by
  induction count generalizing d l with
  | zero => simp [several]
  | succ n ih =>
    simp only [several]
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)

theorem Dice.several_mem {A : Type} {d : Dice} {l : List (A × Nat)} {count : Nat} {a : A} (h : a ∈ (d.several l count).1) :
    ∃ w, (a,w) ∈ l := by
  induction count generalizing d l with
  | zero => simp [several] at h
  | succ n ih =>
    simp only [several] at h
    split at h
    · simp at h
    · rename_i i b w eq
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨j,-,found⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨x,at_,same⟩ := Option.map_eq_some_iff.mp found
        cases same
        exact ⟨w,List.mem_of_getElem? at_⟩
      · obtain ⟨v,mem⟩ := ih h
        exact ⟨v,List.mem_of_mem_eraseIdx mem⟩

end Gamelib.Lab
