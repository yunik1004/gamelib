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

/-- A failed opening disproves convergence by the deadline. A cutoff leaves
at least one opening untested. An empty roster cannot hold any players. -/
inductive Settlement (A : Type) where
  | invalidRoster
  | passed
  | failed (opening : List (A × Nat))
  | cutoff
  deriving DecidableEq, Repr

section
omit [DecidableEq A] [Hashable A]
variable (test : List (A × Nat) → Bool)

-- A missing cap permits exhaustive traversal. Return unused fuel to sibling branches.
private abbrev Scan (A : Type) := Except (Settlement A) (Option Nat)

private def checkOne (rows : List (A × Nat)) : Option Nat → Scan A
  | some 0 => .error .cutoff
  | fuel => if test rows then .ok (fuel.map Nat.pred) else .error (.failed rows)

private def inspect : List (List (A × Nat)) → Option Nat → Scan A
  | [], fuel => .ok fuel
  | rows :: rest, fuel => (checkOne test rows fuel).bind (inspect rest)

private theorem inspect_append (xs ys : List (List (A × Nat))) (fuel : Option Nat) :
    inspect test (xs ++ ys) fuel = (inspect test xs fuel).bind (inspect test ys) := by
  induction xs generalizing fuel with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,inspect,inspect]
    cases checkOne test x fuel
    · rfl
    · exact ih _

private def scan (branch : Nat → Option Nat → Scan A) (first : Nat) : Nat → Option Nat → Scan A
  | 0, fuel => .ok fuel
  | count+1, fuel => match branch first fuel with
    | .error e => .error e
    | .ok next => scan branch (first+1) count next

private theorem scan_eq (rows : Nat → List (List (A × Nat))) (first count : Nat)
    (fuel : Option Nat) :
    scan (fun k => inspect test (rows k)) first count fuel =
      inspect test ((List.range' first count).flatMap rows) fuel := by
  induction count generalizing first fuel with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons,inspect_append,scan]
    cases inspect test (rows first) fuel
    · rfl
    · exact ih _ _

private def visit (acc : List (A × Nat)) : List A → Nat → Option Nat → Scan A
  | [], n, fuel => if n == 0 then checkOne test acc.reverse fuel else .ok fuel
  | [a], n, fuel => checkOne test ((a,n)::acc).reverse fuel
  | a :: rest, n, fuel =>
    scan (fun k => visit ((a,k)::acc) rest (n-k)) 0 (n+1) fuel

private theorem visit_eq (acc : List (A × Nat)) (roster : List A) (n : Nat) :
    visit test acc roster n =
      inspect test ((allocations roster n).map (acc.reverse ++ ·)) := by
  funext fuel
  induction roster generalizing acc n fuel with
  | nil =>
    cases n
    · simp [visit,allocations,inspect]
      cases checkOne test acc.reverse fuel <;> rfl
    · simp [visit,allocations,inspect]
  | cons a rest ih =>
    cases rest
    case nil =>
      simp [visit,allocations,inspect]
      cases checkOne test (acc.reverse ++ [(a,n)]) fuel <;> rfl
    simp only [visit,allocations,List.map_flatMap,List.map_map,List.range_eq_range']
    simp only [fun acc n => funext (ih acc n)]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,Function.comp_def]
    rw [scan_eq]

private theorem inspect_all (xs : List (List (A × Nat))) :
    (inspect test xs none).toOption.isSome = xs.all test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [inspect,checkOne,h,Except.bind] <;> first | exact ih | rfl

end

private def checkAll (roster : List A) (budget : Nat) : Bool :=
  !roster.isEmpty && (visit (p.settledBy model · budget) [] roster p.size none).toOption.isSome

@[csimp] private theorem allSettleBy_eq : @allSettleBy = @checkAll := by
  funext A _ _ p model roster budget
  simp [allSettleBy,checkAll,visit_eq,inspect_all]

/-- Check at most `limit` openings in allocation order. The round budget
applies separately to each opening. A failure includes the first table
that missed the deadline. A cutoff leaves the other tables unchecked.
Repeated strategies keep separate positions in each opening. -/
def auditSettlement (roster : List A) (budget limit : Nat) : Settlement A :=
  if roster.isEmpty then .invalidRoster else if limit == 0 then .cutoff else
    match visit (p.settledBy model · budget) [] roster p.size (some limit) with
    | .ok _ => .passed
    | .error e => e

omit [DecidableEq A] [Hashable A] in
private theorem inspect_eq (test : List (A × Nat) → Bool) (xs : List (List (A × Nat)))
    (limit : Nat) :
    inspect test xs (some limit) =
      match (xs.take limit).find? (fun x => !test x) with
      | some x => .error (.failed x)
      | none => if xs.length ≤ limit then .ok (some (limit-xs.length)) else .error .cutoff := by
  induction xs generalizing limit with
  | nil => simp [inspect]
  | cons x xs ih =>
    cases limit
    · simp [inspect,checkOne,Except.bind]
    · cases h : test x <;> simp [inspect,checkOne,Except.bind,h,ih]

omit [DecidableEq A] [Hashable A] in
private theorem allocations_nonempty (roster : List A) (n : Nat) (h : roster ≠ []) :
    allocations roster n ≠ [] := by
  cases roster with
  | nil => contradiction
  | cons a rest =>
    have zero : Distribution.totalWeight (rest.map (·,0)) = 0 := by
      induction rest <;> simp_all [Distribution.totalWeight]
    have entry : (a,n) :: rest.map (·,0) ∈ allocations (a::rest) n := by
      apply (mem_allocations ..).mpr
      simp [Function.comp_def,Distribution.totalWeight] at zero
      simp [Function.comp_def,Distribution.totalWeight,zero]
    exact List.ne_nil_of_mem entry

/-- The streaming audit agrees with searching the corresponding prefix
of the exhaustive list. Use this equation for proofs on small rosters. -/
theorem auditSettlement_eq (roster : List A) (budget limit : Nat) :
    p.auditSettlement model roster budget limit =
      if roster.isEmpty then .invalidRoster else
        let xs := allocations roster p.size
        match (xs.take limit).find? (fun x => !p.settledBy model x budget) with
        | some x => .failed x
        | none => if xs.length ≤ limit then .passed else .cutoff := by
  simp [auditSettlement,visit_eq,inspect_eq]
  by_cases h : roster = []
  · simp [h]
  by_cases z : limit = 0
  · simp [h,z,allocations_nonempty roster p.size h]
  grind

theorem auditSettlement_passed {roster : List A} {budget limit : Nat}
    (ok : p.auditSettlement model roster budget limit = .passed) :
    p.allSettleBy model roster budget := by
  rw [auditSettlement_eq] at ok
  dsimp at ok
  split at ok
  · contradiction
  next nonempty =>
    split at ok
    · contradiction
    next missed =>
      split at ok
      next fits =>
        rw [List.take_of_length_le fits] at missed
        simpa [allSettleBy,nonempty,List.find?_eq_none] using missed
      · contradiction

theorem auditSettlement_failed {roster : List A} {budget limit : Nat} {rows : List (A × Nat)}
    (bad : p.auditSettlement model roster budget limit = .failed rows) :
    rows.map Prod.fst = roster ∧ Distribution.totalWeight rows = p.size ∧
      p.settledBy model rows budget = false := by
  rw [auditSettlement_eq] at bad
  dsimp at bad
  split at bad
  · contradiction
  split at bad
  next found =>
    cases bad
    have member := List.mem_of_find?_eq_some found
    obtain ⟨keys,total⟩ := (mem_allocations _ _ _).mp (List.mem_of_mem_take member)
    exact ⟨keys,total,by simpa using List.find?_some found⟩
  · split at bad <;> contradiction

/-- At a cutoff, each tested opening passed. At least one opening remains. -/
theorem auditSettlement_cutoff_iff (roster : List A) (budget limit : Nat) :
    p.auditSettlement model roster budget limit = .cutoff ↔
      limit < (allocations roster p.size).length ∧
      ∀ rows ∈ (allocations roster p.size).take limit, p.settledBy model rows budget := by
  rw [auditSettlement_eq]
  dsimp
  by_cases h : roster = []
  · simp [h,allocations,Nat.ne_of_gt p.positive]
  simp only [List.isEmpty_iff,h,ite_false]
  split
  next eq =>
    have b := List.find?_some eq
    have m := List.mem_of_find?_eq_some eq
    grind
  next eq =>
    simp [List.find?_eq_none] at eq
    grind

end Gamelib.Population
