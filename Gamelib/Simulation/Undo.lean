/-! Keep a bounded history of edits. Record one snapshot per accepted edit.
An undo moves to an older snapshot. A redo moves to a newer one.
Recording a new edit after an undo discards the old branch. -/

namespace Gamelib

/-- The nearest snapshots come first on both sides of `current`.
The limit counts all saved snapshots and excludes the current value. -/
structure Undo (S : Type u) where
  limit : Nat
  current : S
  past : List S
  future : List S
  bounded : past.length + future.length ≤ limit
  deriving Repr, DecidableEq

namespace Undo
variable {S : Type u}

/-- Open a history with no saved edits. A zero limit keeps only the current value. -/
def start (limit : Nat) (current : S) : Undo S :=
  ⟨limit,current,[],[],Nat.zero_le _⟩

/-- Accept an edit, even if its value equals the current value.
Clear the redo history. Drop the oldest snapshot if the history is full. -/
def record (s : Undo S) (value : S) : Undo S :=
  ⟨s.limit,value,(s.current :: s.past).take s.limit,[],by simp [Nat.min_le_left]⟩

/-- Keep the entire history if the proposed value equals the current value.
Otherwise record one edit and clear the redo history. -/
def recordIfChanged [DecidableEq S] (s : Undo S) (value : S) : Undo S :=
  if value = s.current then s else s.record value

/-- Restore the previous value. Return `none` at the oldest retained snapshot. -/
def undo? : Undo S → Option (Undo S)
  | ⟨_,_,[],_,_⟩ => none
  | ⟨n,x,p :: ps,fs,h⟩ =>
    some ⟨n,p,ps,x :: fs,by simp only [List.length_cons] at *; omega⟩

/-- Restore the next value. Return `none` when no undone edits remain. -/
def redo? : Undo S → Option (Undo S)
  | ⟨_,_,_,[],_⟩ => none
  | ⟨n,x,ps,f :: fs,h⟩ =>
    some ⟨n,f,x :: ps,fs,by simp only [List.length_cons] at *; omega⟩

variable (s : Undo S)

@[simp] theorem undo?_eq_none : s.undo? = none ↔ s.past = [] := by
  obtain ⟨_,_,past,_,_⟩ := s
  cases past <;> simp [undo?]

@[simp] theorem redo?_eq_none : s.redo? = none ↔ s.future = [] := by
  obtain ⟨_,_,_,future,_⟩ := s
  cases future <;> simp [redo?]

@[simp] theorem redo?_record (value : S) : (s.record value).redo? = none := rfl

section
variable [DecidableEq S]

@[simp] theorem recordIfChanged_current : s.recordIfChanged s.current = s := by
  simp [recordIfChanged]

theorem recordIfChanged_of_ne {value : S} (h : value ≠ s.current) :
    s.recordIfChanged value = s.record value := ite_eq_right h

@[simp] theorem recordIfChanged_eq_self_iff (value : S) :
    s.recordIfChanged value = s ↔ value = s.current := by
  by_cases h : value = s.current
  · simp [h]
  · rw [s.recordIfChanged_of_ne h]
    exact ⟨fun e => congrArg current e, fun e => (h e).elim⟩

/-- A repeated value preserves the next redo. A different value removes it. -/
theorem redo?_recordIfChanged (value : S) :
    (s.recordIfChanged value).redo? = if value = s.current then s.redo? else none := by
  unfold recordIfChanged
  split <;> rfl

end

/-- The previous current value remains available even when recording evicts an older edit. -/
theorem undo?_record (value : S) (h : 0 < s.limit) :
    (s.record value).undo?.map current = some s.current := by
  obtain ⟨n,x,ps,fs,hb⟩ := s
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ => rfl

/-- A successful undo followed by a redo restores both stacks and the current value. -/
theorem redo?_of_undo? {t : Undo S} (h : s.undo? = some t) : t.redo? = some s := by
  obtain ⟨_,_,past,_,_⟩ := s
  cases past <;> simp [undo?] at h
  subst t
  rfl

/-- A successful redo followed by an undo restores the entire history. -/
theorem undo?_of_redo? {t : Undo S} (h : s.redo? = some t) : t.undo? = some s := by
  obtain ⟨_,_,_,future,_⟩ := s
  cases future <;> simp [redo?] at h
  subst t
  rfl

end Undo
end Gamelib
