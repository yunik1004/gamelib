import Gamelib.Time.Spacetime.Basic

/-! Schedule repeated events in groups. Query a single event without expanding the wave. -/

namespace Gamelib.Wave

/-- Measure the delay from the preceding event or the start of the wave.
Use the same tick unit for all groups. An empty group consumes no time.
The event function receives a zero-based index within its group. -/
structure Group (E : Type) where
  delay : Nat
  count : Nat
  spacing : Nat
  emit : Nat → E
  deriving Inhabited

variable {E : Type}

private def Group.offset (g : Group E) (start i : Nat) :=
  start + g.delay + i * g.spacing

private def Group.stop (g : Group E) (start : Nat) :=
  if g.count = 0 then start else g.offset start (g.count-1)

private def Group.row (g : Group E) (start i : Nat) : Timed Nat E :=
  ⟨g.offset start i,g.emit i⟩

/-- Count all events, including simultaneous events. -/
def count (groups : List (Group E)) := (groups.map Group.count).sum

/-- Read one event by its zero-based index in the wave. Skip entire groups
without running their event functions. Return none past the last event. -/
def event? (start : Nat) : List (Group E) → Nat → Option (Timed Nat E)
  | [],_ => none
  | g :: rest,i =>
    if i < g.count then some (g.row start i) else event? (g.stop start) rest (i-g.count)

private def collect (start : Nat) (rev : Timeline Nat E) : List (Group E) → Timeline Nat E
  | [] => rev.reverse
  | g :: rest => collect (g.stop start) (((List.range g.count).map (g.row start)).reverse ++ rev) rest

/-- Expand all groups. Keep declaration order when times coincide. -/
def schedule (start : Nat) (groups : List (Group E)) := collect start [] groups

private theorem collect_eq (start : Nat) (rev : Timeline Nat E) (groups : List (Group E)) :
    collect start rev groups = rev.reverse ++ schedule start groups := by
  induction groups generalizing start rev with
  | nil => simp [schedule,collect]
  | cons g rest ih =>
    unfold schedule
    simp only [collect]
    rw [ih,ih _ (_ ++ [])]
    simp

private theorem schedule_cons (start : Nat) (g : Group E) (rest : List (Group E)) :
    schedule start (g :: rest) =
      (List.range g.count).map (g.row start) ++ schedule (g.stop start) rest := by
  unfold schedule
  rw [collect,collect_eq]
  simp [schedule]

theorem length_schedule (start : Nat) (groups : List (Group E)) :
    (schedule start groups).length = count groups := by
  induction groups generalizing start with
  | nil => rfl
  | cons g rest ih => simp [schedule_cons,ih,count]

theorem event?_eq (start : Nat) (groups : List (Group E)) (i : Nat) :
    event? start groups i = (schedule start groups)[i]? := by
  induction groups generalizing start i with
  | nil => rfl
  | cons g rest ih =>
    rw [event?,schedule_cons]
    split
    · rename_i h
      rw [List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa)]
      simp
    · rename_i h
      rw [List.getElem?_append_right (by simp;omega),ih]
      simp

theorem schedule_bounds (start : Nat) (groups : List (Group E)) :
    (∀ x ∈ schedule start groups, start ≤ x.atTime) ∧
      (schedule start groups).Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  induction groups generalizing start with
  | nil => simp [schedule,collect]
  | cons g rest ih =>
    obtain ⟨lo,ord⟩ := ih (g.stop start)
    rw [schedule_cons,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,List.pairwise_lt_range.imp ?_,ord,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with m | m
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
        simp [Group.row,Group.offset]; omega
      · apply Nat.le_trans _ (lo x m)
        unfold Group.stop
        split <;> simp [Group.offset] <;> omega
    · intro i j lt
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt lt)) _
    · intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      apply Nat.le_trans _ (lo y hy)
      rw [Group.stop,ite_eq_right (by omega)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show i ≤ g.count-1 by omega)) _

end Gamelib.Wave
