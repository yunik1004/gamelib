import Gamelib.Core.Foundation.Sum

namespace Gamelib

variable {α : Type}

/-- Read events from oldest to newest. Return `some true` if the goal occurs
before any cutoff. Return `some false` if the cutoff comes first or the
same event satisfies both tests. Return `none` while neither has occurred.
Combine simultaneous signals in one event if the cutoff must win ties. -/
def beforeCutoff? (goal cutoff : α → Bool) : List α → Option Bool
  | [] => none
  | x :: xs =>
    if cutoff x then some false
    else if goal x then some true
    else beforeCutoff? goal cutoff xs

theorem beforeCutoff?_eq_true_iff (goal cutoff : α → Bool) (events : List α) :
    beforeCutoff? goal cutoff events = some true ↔ events.findIdx goal < events.findIdx cutoff := by
  induction events with
  | nil => simp [beforeCutoff?]
  | cons x xs ih =>
    cases hc : cutoff x <;> cases hg : goal x <;>
      simp [beforeCutoff?, List.findIdx_cons, hc, hg, ih]

theorem beforeCutoff?_eq_none_iff (goal cutoff : α → Bool) (events : List α) :
    beforeCutoff? goal cutoff events = none ↔
      events.any goal = false ∧ events.any cutoff = false := by
  induction events with
  | nil => simp [beforeCutoff?]
  | cons x xs ih =>
    cases hc : cutoff x <;> cases hg : goal x <;> simp [beforeCutoff?, hc, hg, ih]

/-- A later batch can decide the result only if the first batch left it open. -/
theorem beforeCutoff?_append (goal cutoff : α → Bool) (xs ys : List α) :
    beforeCutoff? goal cutoff (xs ++ ys) =
      (beforeCutoff? goal cutoff xs).or (beforeCutoff? goal cutoff ys) := by
  induction xs with
  | nil => simp [beforeCutoff?]
  | cons x xs ih =>
    cases hc : cutoff x <;> cases hg : goal x <;> simp [beforeCutoff?, hc, hg, ih]

/-- Total for the current run of successes and the largest total so far. -/
structure StreakCount where
  current : Nat := 0
  best : Nat := 0
  deriving Repr, DecidableEq

namespace StreakCount

/-- A rejected event resets only the current run. -/
def step (s : StreakCount) (success : Bool) : StreakCount :=
  if success then ⟨s.current + 1, max s.best (s.current + 1)⟩ else ⟨0, s.best⟩

/-- Add the weight of a successful event. A failure discards its weight
and resets only the current total. -/
def weightedStep (s : StreakCount) (success : Bool) (weight : Nat) : StreakCount :=
  if success then ⟨s.current + weight, max s.best (s.current + weight)⟩ else ⟨0, s.best⟩

end StreakCount

/-- Read events from oldest to newest. An empty history has both counts at zero. -/
def streaks (accept : α → Bool) (events : List α) : StreakCount :=
  events.foldl (fun s a => s.step (accept a)) {}

theorem streaks_append (accept : α → Bool) (xs ys : List α) :
    streaks accept (xs ++ ys) =
      ys.foldl (fun s a => s.step (accept a)) (streaks accept xs) := by
  simp [streaks]

/-- Sum weights in each run of accepted events, oldest first.
An accepted event of weight zero keeps the run open. A rejection ends it.
An empty history gives zero for both totals. -/
def weightedStreaks (accept : α → Bool) (weight : α → Nat) (events : List α) : StreakCount :=
  events.foldl (fun s a => s.weightedStep (accept a) (weight a)) {}

theorem weightedStreaks_unit (accept : α → Bool) (xs : List α) :
    weightedStreaks accept (fun _ => 1) xs = streaks accept xs := rfl

theorem weightedStreaks_append (accept : α → Bool) (weight : α → Nat) (xs ys : List α) :
    weightedStreaks accept weight (xs ++ ys) =
      ys.foldl (fun s a => s.weightedStep (accept a) (weight a)) (weightedStreaks accept weight xs) := by
  simp [weightedStreaks]

theorem weightedStreaks_current (accept : α → Bool) (weight : α → Nat) (xs : List α) :
    (weightedStreaks accept weight xs).current = sumBy weight (xs.reverse.takeWhile accept) := by
  suffices ∀ ys : List α, (weightedStreaks accept weight ys.reverse).current =
      sumBy weight (ys.takeWhile accept) by
    simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    cases h : accept a <;> simp [List.reverse_cons, weightedStreaks_append, StreakCount.weightedStep,
      h, ih, Nat.add_comm]

/-- A run with weight at least `n` ends at some prefix exactly when the
best total reaches `n`. The empty prefix witnesses zero. -/
theorem weightedStreaks_best_iff (accept : α → Bool) (weight : α → Nat) (xs : List α) (n : Nat) :
    n ≤ (weightedStreaks accept weight xs).best ↔
      ∃ ys zs, xs = ys ++ zs ∧ n ≤ sumBy weight (ys.reverse.takeWhile accept) := by
  simp only [← weightedStreaks_current]
  constructor
  · suffices ∀ ws : List α, n ≤ (weightedStreaks accept weight ws.reverse).best →
        ∃ ys zs, ws.reverse = ys ++ zs ∧ n ≤ (weightedStreaks accept weight ys).current by
      simpa using this xs.reverse
    intro ws
    induction ws with
    | nil => exact fun h => ⟨[], [], rfl, h⟩
    | cons a ws ih =>
      rw [List.reverse_cons]
      intro h
      by_cases prev : n ≤ (weightedStreaks accept weight ws.reverse).best
      · obtain ⟨ys,zs,eq,hit⟩ := ih prev
        exact ⟨ys,zs ++ [a], by rw [eq, List.append_assoc], hit⟩
      · refine ⟨_, [], (List.append_nil _).symm, ?_⟩
        cases ha : accept a <;> simp [weightedStreaks_append, StreakCount.weightedStep, ha] at h ⊢ <;> omega
  · rintro ⟨ys,zs,rfl,hit⟩
    have bound : (weightedStreaks accept weight ys).current ≤ (weightedStreaks accept weight ys).best := by
      apply List.foldlRecOn (motive := fun s : StreakCount => s.current ≤ s.best)
        ys (fun s a => s.weightedStep (accept a) (weight a)) (b := {})
      · exact Nat.le_refl 0
      · intro s _ a _
        unfold StreakCount.weightedStep
        split <;> simp <;> omega
    rw [weightedStreaks_append]
    apply List.foldlRecOn (motive := fun s : StreakCount => n ≤ s.best)
    · exact Nat.le_trans hit bound
    · intro s ih a _
      unfold StreakCount.weightedStep
      split <;> simp <;> omega

private theorem sumBy_unit (xs : List α) : sumBy (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [sumBy_eq] at ih; simp [ih, Nat.add_comm]

theorem streaks_current (accept : α → Bool) (xs : List α) :
    (streaks accept xs).current = (xs.reverse.takeWhile accept).length := by
  simpa only [weightedStreaks_unit, sumBy_unit] using weightedStreaks_current accept (fun _ => 1) xs

/-- A run of at least `n` successes ends at some prefix exactly when the best
count reaches `n`. The empty prefix witnesses zero. -/
theorem streaks_best_iff (accept : α → Bool) (xs : List α) (n : Nat) :
    n ≤ (streaks accept xs).best ↔
      ∃ ys zs, xs = ys ++ zs ∧ n ≤ (ys.reverse.takeWhile accept).length := by
  simpa only [weightedStreaks_unit, sumBy_unit] using weightedStreaks_best_iff accept (fun _ => 1) xs n

/-- Keep the last accepted key and the current and best run lengths. -/
structure KeyStreak (K : Type) where
  lastKey : Option K := none
  counts : StreakCount := {}
  deriving Repr, DecidableEq

section
variable {K : Type} [DecidableEq K]

/-- A different key starts at one. A missing key ends the run. -/
def KeyStreak.step (s : KeyStreak K) (key : Option K) : KeyStreak K :=
  match key with
  | none => ⟨none,s.counts.step false⟩
  | some k =>
    let prior := if s.lastKey = some k then s.counts.current else 0
    ⟨some k,⟨prior+1,max s.counts.best (prior+1)⟩⟩

/-- Read events from oldest to newest. Count consecutive equal keys.
A missing key breaks the run even when the next key matches the previous one. -/
def keyStreaks (key : α → Option K) (events : List α) : KeyStreak K :=
  events.foldl (fun s a => s.step (key a)) {}

theorem keyStreaks_append (key : α → Option K) (xs ys : List α) :
    keyStreaks key (xs ++ ys) =
      ys.foldl (fun s a => s.step (key a)) (keyStreaks key xs) := by
  simp [keyStreaks]

private theorem fromEnd {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ ys x, motive ys → motive (ys ++ [x])) :
    motive xs := by
  suffices ∀ ys : List α, motive ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using append_singleton ys.reverse y ih

/-- For any key, the active count agrees with counting only that key as a success. -/
theorem keyStreaks_current (key : α → Option K) (xs : List α) (k : K) :
    (if (keyStreaks key xs).lastKey = some k then (keyStreaks key xs).counts.current else 0) =
      (streaks (fun a => key a == some k) xs).current := by
  induction xs using fromEnd with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [keyStreaks_append,streaks_append]
    cases h : key x with
    | none => simp [h,KeyStreak.step,StreakCount.step]
    | some b =>
      by_cases eq : b = k
      · subst b
        simp [h,KeyStreak.step,StreakCount.step,ih]
      · simp [h,KeyStreak.step,StreakCount.step,eq]

/-- A positive target requires one key to reach it. Zero also holds when
the key type is empty. -/
theorem keyStreaks_best_iff (key : α → Option K) (xs : List α) (n : Nat) :
    n ≤ (keyStreaks key xs).counts.best ↔
      n = 0 ∨ ∃ k, n ≤ (streaks (fun a => key a == some k) xs).best := by
  have reach (a b : Nat) : n ≤ max a b ↔ n ≤ a ∨ n ≤ b := by omega
  induction xs using fromEnd with
  | nil => simp [keyStreaks,streaks]
  | append_singleton xs x ih =>
    rw [keyStreaks_append]
    simp only [streaks_append,List.foldl_cons,List.foldl_nil]
    cases h : key x with
    | none => simpa [KeyStreak.step,StreakCount.step] using ih
    | some b =>
      simp only [KeyStreak.step,keyStreaks_current,reach,ih]
      constructor
      · rintro (old | current)
        · rcases old with z | ⟨k,hk⟩
          · exact .inl z
          · right
            refine ⟨k,?_⟩
            unfold StreakCount.step
            split <;> simp <;> omega
        · exact .inr ⟨b,by simp [StreakCount.step,reach,current]⟩
      · rintro (z | ⟨k,hk⟩)
        · exact .inl (.inl z)
        by_cases eq : b = k
        · subst k
          simp [StreakCount.step,reach] at hk
          exact hk.imp_left fun h => .inr ⟨b,h⟩
        · exact .inl (.inr ⟨k,by simpa [StreakCount.step,eq] using hk⟩)

end

/-- The first accepted value remains fixed across retries. -/
def latch (stored : Option α) (value : α) : α := stored.getD value

theorem latch_stable (stored : Option α) (a b : α) :
    latch (some (latch stored a)) b = latch stored a := rfl

def recoverValid (valid : α → Bool) (primary backup : α) : Option α :=
  [primary, backup].find? valid

/-- Counters belong to the issuing category, independently of live entities. -/
def issueSerial [DecidableEq α] (last : α → Nat) (category : α) : Nat × (α → Nat) :=
  let serial := last category + 1
  (serial, fun c => if c = category then serial else last c)

theorem issueSerial_increases [DecidableEq α] (last : α → Nat) (c : α) :
    (issueSerial last c).1 < (issueSerial (issueSerial last c).2 c).1 := by
  simp [issueSerial]

inductive Crossing where
  | reach | exceed

def Crossing.fires (mode : Crossing) (threshold before after : Nat) : Bool :=
  match mode with
  | .reach => before < threshold && threshold ≤ after
  | .exceed => before ≤ threshold && threshold < after

/-- Integral of a piecewise constant count over (duration, count) samples. -/
def countTime (samples : List (Nat × Nat)) : Nat :=
  (samples.map fun (duration, count) => duration * count).sum

private def countTimeTR (samples : List (Nat × Nat)) : Nat :=
  sumBy (fun (duration, count) => duration * count) samples

@[csimp] private theorem countTime_fast : countTime = countTimeTR := rfl

/-- Keep the last `limit` entries in chronological order, including duplicates.
Supply entries from oldest to newest. A zero limit keeps no entries. -/
def recent (limit : Nat) (values : List α) : List α :=
  values.drop (values.length - min limit values.length)

theorem recent_length (limit : Nat) (values : List α) :
    (recent limit values).length = min limit values.length := by
  rw [recent, List.length_drop]
  omega

/-- With a fixed limit, discard old entries before adding the next batch. -/
theorem recent_append (limit : Nat) (values batch : List α) :
    recent limit (recent limit values ++ batch) = recent limit (values ++ batch) := by
  unfold recent
  rw [← List.drop_append_of_le_length (by omega : values.length - min limit values.length ≤ values.length),
    List.drop_drop, List.length_drop, List.length_append]
  congr 1
  omega

theorem recent_getLast? (limit : Nat) (values : List α) (positive : 0 < limit) :
    (recent limit values).getLast? = values.getLast? := by
  rw [recent, List.getLast?_drop]
  cases values with
  | nil => rfl
  | cons x xs =>
    simp only [List.length_cons]
    exact ite_eq_right (by omega)

private def trimCost (cost : α → Nat) (excess : Nat) : List α → List α
  | [] => []
  | x :: xs => if excess = 0 then x :: xs else trimCost cost (excess - cost x) xs

/-- Keep the longest suffix whose total cost is at most `budget`.
Supply entries from oldest to newest. A zero budget keeps all trailing
zero-cost entries. If the newest entry alone exceeds the budget, return `[]`. -/
def recentWithin (cost : α → Nat) (budget : Nat) (xs : List α) :=
  trimCost cost (sumBy cost xs - budget) xs

section
variable (cost : α → Nat) (budget : Nat)

@[simp] theorem recentWithin_nil : recentWithin cost budget [] = [] := rfl

theorem recentWithin_cons (x : α) (xs : List α) :
    recentWithin cost budget (x :: xs) =
      if sumBy cost (x :: xs) ≤ budget then x :: xs else recentWithin cost budget xs := by
  unfold recentWithin
  rw [trimCost]
  simp only [Nat.sub_eq_zero_iff_le]
  have eq : sumBy cost (x :: xs) - budget - cost x = sumBy cost xs - budget := by
    simp only [sumBy_eq,List.map_cons,List.sum_cons]
    omega
  rw [eq]

theorem recentWithin_suffix (xs : List α) : recentWithin cost budget xs <:+ xs := by
  induction xs with
  | nil => exact List.suffix_refl _
  | cons x xs ih =>
    rw [recentWithin_cons]
    split
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons x xs)

theorem recentWithin_le (xs : List α) : sumBy cost (recentWithin cost budget xs) ≤ budget := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [recentWithin_cons]
    split <;> assumption

/-- Every suffix that fits is a suffix of the retained entries. -/
theorem recentWithin_maximal {xs ys : List α} (suffix : ys <:+ xs)
    (fits : sumBy cost ys ≤ budget) : ys <:+ recentWithin cost budget xs := by
  induction xs with
  | nil => exact suffix
  | cons x xs ih =>
    rw [recentWithin_cons]
    split
    · exact suffix
    · apply ih
      exact (List.suffix_cons_iff.mp suffix).resolve_left (by rintro rfl; contradiction)

/-- For fixed costs and budget, a later batch never needs discarded entries. -/
theorem recentWithin_append (xs batch : List α) :
    recentWithin cost budget (recentWithin cost budget xs ++ batch) =
      recentWithin cost budget (xs ++ batch) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [recentWithin_cons cost budget x xs]
    split
    · rfl
    · rename_i over
      rw [List.cons_append, recentWithin_cons cost budget x (xs ++ batch),
        ite_eq_right, ih]
      simp only [sumBy_eq,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
      omega

end

/-- Supply measurements from oldest to newest. Exclude invalid attempts first.
Average the last `limit` values, or all values if fewer are available.
Return `none` for a zero limit or an empty history. -/
def recentMean? (limit : Nat) (values : List Rat) : Option Rat :=
  let n := min limit values.length
  if n == 0 then none else some ((recent limit values).sum / (n : Rat))

theorem recentMean?_eq_none (limit : Nat) (values : List Rat) :
    recentMean? limit values = none ↔ limit = 0 ∨ values = [] := by
  cases values <;> cases limit <;> simp [recentMean?]

/-- Nearest-rank percentile. An empty sample or an invalid percentile has no rank. -/
def nearestRank (percent : Nat) (values : List Nat) : Option Nat :=
  if percent == 0 || percent > 100 then none
  else values.mergeSort[(percent * values.length + 99) / 100 - 1]?

end Gamelib

namespace Gamelib

/-- The latest boundary at or before a value preserves all boundary comparisons. -/
theorem boundaryRepresentative (cuts : List Nat) (x : Nat) (nonempty : ∃ n ∈ cuts, n ≤ x) :
    ∃ y ∈ cuts, y ≤ x ∧ ∀ n ∈ cuts, n ≤ x ↔ n ≤ y := by
  let prior := cuts.filter (· ≤ x)
  obtain ⟨n,mem,le⟩ := nonempty
  have hn : n ∈ prior := List.mem_filter.mpr ⟨mem,decide_eq_true le⟩
  have h := List.ne_nil_of_mem hn
  let y := prior.max h
  obtain ⟨my,byx⟩ := List.mem_filter.mp (List.max_mem h)
  have yx : y ≤ x := of_decide_eq_true byx
  refine ⟨y,my,yx,fun k hk => ⟨fun kx => ?_,fun ky => Nat.le_trans ky yx⟩⟩
  have hp : k ∈ prior := List.mem_filter.mpr ⟨hk,decide_eq_true kx⟩
  exact List.le_max_of_mem hp

end Gamelib

namespace Gamelib

/-- The first unequal events. A missing side means that trace ended. -/
structure TraceDiff (E : Type) where
  index : Nat
  expected : Option E
  actual : Option E
  deriving Repr, DecidableEq

namespace TraceDiff
variable {E : Type} [DecidableEq E]

private def scan (i : Nat) : List E → List E → Option (TraceDiff E)
  | [], [] => none
  | [], y :: _ => some ⟨i,none,some y⟩
  | x :: _, [] => some ⟨i,some x,none⟩
  | x :: xs, y :: ys =>
    if x = y then scan (i+1) xs ys else some ⟨i,some x,some y⟩

/-- Compare two traces from index zero, stopping at the first difference. -/
def find (expected actual : List E) := scan 0 expected actual

private theorem scan_spec (i : Nat) (xs ys : List E) :
    match scan i xs ys with
    | none => xs = ys
    | some d => ∃ n, d.index = i+n ∧ xs.take n = ys.take n ∧
        xs[n]? = d.expected ∧ ys[n]? = d.actual ∧ d.expected ≠ d.actual := by
  induction xs generalizing i ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact ⟨0,rfl,rfl,rfl,rfl,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨0,rfl,rfl,rfl,rfl,by simp⟩
    | cons y ys =>
      rw [scan]
      by_cases same : x = y
      · rw [ite_eq_left same]
        subst y
        have spec := ih (i+1) ys
        cases eq : scan (i+1) xs ys <;> rw [eq] at spec
        · exact congrArg (List.cons x) spec
        · obtain ⟨n,pos,before,left,right,ne⟩ := spec
          exact ⟨n+1,by omega,by simp [before],left,right,ne⟩
      · rw [ite_eq_right same]
        exact ⟨0,rfl,rfl,rfl,rfl,by simp [same]⟩

theorem find_spec (xs ys : List E) :
    match find xs ys with
    | none => xs = ys
    | some d => xs.take d.index = ys.take d.index ∧
        xs[d.index]? = d.expected ∧ ys[d.index]? = d.actual ∧ d.expected ≠ d.actual := by
  have spec := scan_spec 0 xs ys
  unfold find
  cases eq : scan 0 xs ys <;> rw [eq] at spec
  · exact spec
  · obtain ⟨n,pos,rest⟩ := spec
    simp only [Nat.zero_add] at pos
    subst n
    exact rest

theorem find_none_iff (xs ys : List E) : find xs ys = none ↔ xs = ys := by
  have spec := find_spec xs ys
  cases eq : find xs ys <;> rw [eq] at spec
  · simp [spec]
  · simp only [reduceCtorEq,false_iff]
    rintro rfl
    exact spec.2.2.2 (spec.2.1.symm.trans spec.2.2.1)

end TraceDiff
end Gamelib
