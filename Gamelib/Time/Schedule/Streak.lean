import Gamelib.Time.Schedule.Window

/-! Find a run of consecutive successes within a rolling time window. -/

namespace Gamelib.Window

/-- Sort by tick and preserve input order for ties. A false event ends a run.
A failure at either end or two adjacent failures produce an empty run. -/
def streakTicks (events : List (Nat × Bool)) : List (List Nat) :=
  let ordered := events.mergeSort (fun a b => a.1 ≤ b.1)
  (ordered.splitOnP (fun e => !e.2)).map (List.map Prod.fst)

/-- Return the earliest tick with `count` consecutive successes in the last
`width` ticks, including the current tick. A miss resets the count immediately,
even between hits at the same tick. Zero width or count gives no result. -/
def firstStreak? (width count : Nat) (events : List (Nat × Bool)) : Option Nat :=
  ((streakTicks events).filterMap (firstBurst? width count)).min?

@[simp] theorem firstStreak?_zero_width (count : Nat) (events : List (Nat × Bool)) :
    firstStreak? 0 count events = none := by
  simp [firstStreak?]

@[simp] theorem firstStreak?_zero_count (width : Nat) (events : List (Nat × Bool)) :
    firstStreak? width 0 events = none := by
  simp [firstStreak?]

private theorem minBy (xs : List Nat) (d : Nat) :
    (∃ z, xs.min? = some z ∧ z ≤ d) ↔ ∃ z ∈ xs, z ≤ d := by
  constructor
  · rintro ⟨z,h,le⟩
    exact ⟨z,List.min?_mem h,le⟩
  · rintro ⟨z,mem,le⟩
    cases h : xs.min? with
    | none => simp [List.min?_eq_none_iff.mp h] at mem
    | some x => exact ⟨x,rfl,Nat.le_trans ((List.min?_eq_some_iff.mp h).2 z mem) le⟩

/-- A result by the deadline requires one uninterrupted run to supply all
the hits within the same window. The deadline itself counts. -/
theorem firstStreak?_by (width count : Nat) (events : List (Nat × Bool)) (deadline : Nat) :
    (∃ z, firstStreak? width count events = some z ∧ z ≤ deadline) ↔
      0 < count ∧ ∃ run ∈ streakTicks events, ∃ t, t ≤ deadline ∧
        count ≤ (run.filter fun s => s ≤ t && t < s + width).length := by
  rw [firstStreak?,minBy]
  constructor
  · rintro ⟨z,mem,le⟩
    obtain ⟨run,hr,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨pos,hit⟩ := (firstBurst?_by width count run deadline).mp ⟨z,h,le⟩
    exact ⟨pos,run,hr,hit⟩
  · rintro ⟨pos,run,hr,hit⟩
    obtain ⟨z,h,le⟩ := (firstBurst?_by width count run deadline).mpr ⟨pos,hit⟩
    exact ⟨z,List.mem_filterMap.mpr ⟨run,hr,h⟩,le⟩

/-- A result identifies a qualifying run. All runs fall short at earlier ticks. -/
theorem firstStreak?_eq_some (width count : Nat) (events : List (Nat × Bool)) (z : Nat) :
    firstStreak? width count events = some z ↔
      0 < count ∧ (∃ run ∈ streakTicks events,
        count ≤ (run.filter fun s => s ≤ z && z < s + width).length) ∧
      ∀ run ∈ streakTicks events, ∀ t < z,
        (run.filter fun s => s ≤ t && t < s + width).length < count := by
  rw [firstStreak?,List.min?_eq_some_iff]
  constructor
  · rintro ⟨mem,low⟩
    obtain ⟨run,hr,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨pos,hit,_⟩ := (firstBurst?_eq_some width count run z).mp h
    refine ⟨pos,⟨run,hr,hit⟩,?_⟩
    intro ys hy t ht
    apply Nat.lt_of_not_ge
    intro enough
    obtain ⟨x,hx,le⟩ := (firstBurst?_by width count ys t).mpr ⟨pos,t,Nat.le_refl _,enough⟩
    exact Nat.not_le_of_gt ht (Nat.le_trans (low x (List.mem_filterMap.mpr ⟨ys,hy,hx⟩)) le)
  · rintro ⟨pos,⟨run,hr,hit⟩,early⟩
    refine ⟨List.mem_filterMap.mpr ⟨run,hr,
      (firstBurst?_eq_some width count run z).mpr ⟨pos,hit,early run hr⟩⟩,?_⟩
    intro x mem
    obtain ⟨ys,hy,h⟩ := List.mem_filterMap.mp mem
    exact Nat.le_of_not_gt fun lt =>
      Nat.not_le_of_gt (early ys hy x lt) ((firstBurst?_eq_some width count ys x).mp h).2.1

end Gamelib.Window
