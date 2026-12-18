import Gamelib.Simulation.StrategyPopulation

/-! Exhaustive convergence checks for finite strategy rosters. -/

namespace Gamelib.Population

variable {A : Type}

/-- Enumerate every allocation in the given order, retaining zero rows. -/
def allocations : List A → Nat → List (List (A × Nat))
  | [], n => if n == 0 then [[]] else []
  | [a], n => [[(a,n)]]
  | a :: rest, n => (List.range (n+1)).flatMap fun k =>
      (allocations rest (n-k)).map ((a,k) :: ·)

theorem mem_allocations (rows : List (A × Nat)) (roster : List A) (n : Nat) :
    rows ∈ allocations roster n ↔
      rows.map Prod.fst = roster ∧ Distribution.totalWeight rows = n := by
  induction roster generalizing n rows with
  | nil =>
    cases rows <;> cases n <;> simp [allocations,Distribution.totalWeight]
  | cons a rest ih =>
    cases rest
    case nil =>
      cases rows with
      | nil => simp [allocations]
      | cons pair xs =>
        obtain ⟨b,w⟩ := pair
        cases xs <;> simp [allocations,Distribution.totalWeight]
    cases rows with
    | nil => simp [allocations]
    | cons row xs =>
      obtain ⟨b,w⟩ := row
      simp only [allocations,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        Prod.mk.injEq,List.map_cons]
      constructor
      · rintro ⟨k,_,ys,h,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨m,t⟩ := (ih _ _).mp h
        exact ⟨⟨rfl,m⟩,show Distribution.totalWeight _ = _ by
          simp [Distribution.totalWeight] at *; omega⟩
      · rintro ⟨⟨rfl,m⟩,t⟩
        simp [Distribution.totalWeight] at t
        refine ⟨w,by omega,xs,(ih _ _).mpr ⟨m,?_⟩,⟨rfl,rfl⟩,rfl⟩
        simp [Distribution.totalWeight]; omega

variable [DecidableEq A] [Hashable A] (p : Population) (model : MetaDynamics A)

/-- Test whether an arbitrary initial table has reached a fixed point by
`budget`. Failure can indicate a cycle, a bad total or too few rounds. -/
def settledBy (rows : List (A × Nat)) (budget : Nat) : Bool :=
  match (p.forecastCounts model rows budget).get? budget with
  | some (.ok r) => p.equilibrium model r
  | _ => false

/-- Check all opening allocations, including pure strategies. The number
of openings grows combinatorially with population and roster size.
Compiled code visits one allocation at a time until the first failure. -/
def allSettleBy (roster : List A) (budget : Nat) : Bool :=
  !roster.isEmpty && (allocations roster p.size).all (p.settledBy model · budget)

theorem settledBy_spec {rows : List (A × Nat)} {budget : Nat}
    (h : p.settledBy model rows budget) :
    ∃ r, p.equilibrium model r ∧ ∀ extra,
      Orbit.after (p.updateCounts model) rows (budget + extra) = .ok r := by
  unfold settledBy at h
  split at h
  · rename_i r found
    exact ⟨r,h,p.forecast_equilibrium model found h⟩
  · contradiction

/-- Different initial allocations may settle at different fixed points. -/
theorem allSettleBy_spec {roster : List A} {budget : Nat}
    (h : p.allSettleBy model roster budget) (rows : List (A × Nat))
    (keys : rows.map Prod.fst = roster) (total : Distribution.totalWeight rows = p.size) :
    ∃ r, p.equilibrium model r ∧ ∀ extra,
      Orbit.after (p.updateCounts model) rows (budget + extra) = .ok r :=
  p.settledBy_spec model (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 rows
    ((mem_allocations _ _ _).mpr ⟨keys,total⟩))

private def scan (test : Nat → Bool) (first : Nat) : Nat → Bool
  | 0 => true
  | count+1 => test first && scan test (first+1) count

private theorem scan_iff (test : Nat → Bool) (first count : Nat) :
    scan test first count ↔ ∀ i, first ≤ i → i < first + count → test i := by
  induction count generalizing first with
  | zero => simp [scan]; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,rest⟩ i lo hi
      by_cases eq : first = i
      · exact eq ▸ h
      · exact rest i (by omega) (by omega)
    · intro h
      exact ⟨h first (by omega) (by omega),fun i lo hi => h i (by omega) (by omega)⟩

private def visit (test : List (A × Nat) → Bool) (acc : List (A × Nat)) :
    List A → Nat → Bool
  | [], n => n != 0 || test acc.reverse
  | [a], n => test ((a,n)::acc).reverse
  | a :: rest, n => scan (fun k => visit test ((a,k)::acc) rest (n-k)) 0 (n+1)

omit [DecidableEq A] [Hashable A] in
private theorem visit_iff (test : List (A × Nat) → Bool) (acc : List (A × Nat))
    (roster : List A) (n : Nat) :
    visit test acc roster n ↔ ∀ xs ∈ allocations roster n, test (acc.reverse ++ xs) := by
  induction roster generalizing acc n with
  | nil => cases n <;> simp [visit,allocations]
  | cons a rest ih =>
    cases rest
    case nil => simp [visit,allocations]
    simp [visit,scan_iff,ih,allocations]
    constructor
    · rintro h xs k hk ys hy rfl
      exact h k hk ys hy
    · exact fun h k hk ys hy => h _ k hk ys hy rfl

-- Stop on the first failed allocation without constructing the remaining tables.
private def checkAll (roster : List A) (budget : Nat) : Bool :=
  !roster.isEmpty && visit (p.settledBy model · budget) [] roster p.size

@[csimp] private theorem allSettleBy_eq : @allSettleBy = @checkAll := by
  funext A _ _ p model roster budget
  apply Bool.eq_iff_iff.mpr
  simp [allSettleBy,checkAll,visit_iff]

end Gamelib.Population
