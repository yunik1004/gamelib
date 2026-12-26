import Gamelib.Verification.Balance.Lab

/-! Search for a plan: a list of moves from a state, or a list of choices such as a build order. A search that finds nothing proves nothing, so measure its power on
a version of the design in which a plan must exist. -/

namespace Gamelib.Lab

/-! ## Beam search -/
section Beam
variable {S M : Type} (moves : S → List M) (step : S → M → Option S) (goal : S → Bool)

/-- Play a list of moves. -/
def follow (s : S) (path : List M) : Option S := path.foldlM step s

private def grow (rank : S → Int) (wide : Nat) (layer : List (S × List M)) : List (S × List M) :=
  let next := layer.flatMap fun (s,path) => (moves s).filterMap fun m => (step s m).map fun t => (t,m :: path)
  -- Rank each state once.
  (((next.map fun x => (rank x.1,x)).mergeSort fun a b => decide (b.1 ≤ a.1)).take wide).map (·.2)

private def beamFrom (rank : S → Int) (wide : Nat) : Nat → List (S × List M) → Option (List M)
  | 0,layer => (layer.find? fun x => goal x.1).map (·.2.reverse)
  | n+1,layer => match layer.find? fun x => goal x.1 with
    | some x => some x.2.reverse
    | none => beamFrom rank wide n (grow moves step rank wide layer)

/-- Keep the `wide` states with the greatest rank after each move, for at most `depth` moves, and give the first list of moves that reaches the goal. The search sees all that the state holds, also
hidden dice. `none` does not prove that no plan exists. -/
def beam (rank : S → Int) (start : S) (wide depth : Nat) : Option (List M) := beamFrom moves step goal rank wide depth [(start,[])]

private theorem grow_sound {rank : S → Int} {wide n : Nat} {start : S} {layer : List (S × List M)}
    (ok : ∀ x ∈ layer, follow step start x.2.reverse = some x.1 ∧ x.2.length = n) :
    ∀ x ∈ grow moves step rank wide layer, follow step start x.2.reverse = some x.1 ∧ x.2.length = n+1 := by
  intro x mem
  simp only [grow,List.mem_map] at mem
  obtain ⟨⟨r,y⟩,mem,rfl⟩ := mem
  have mem := List.mem_mergeSort.mp (List.mem_of_mem_take mem)
  simp only [List.mem_map,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq] at mem
  obtain ⟨z,⟨⟨s,path⟩,in_,m,-,t,go,rfl⟩,-,rfl⟩ := mem
  obtain ⟨a,b⟩ := ok _ in_
  refine ⟨?_,by simp [b]⟩
  simp only [follow] at a
  simp [follow,List.foldlM_append,a,go]

/-- A found plan works: its moves lead from the start to the goal, and it is not longer than `depth`. -/
theorem beam_sound {rank : S → Int} {start : S} {wide depth : Nat} {path : List M} (h : beam moves step goal rank start wide depth = some path) :
    (∃ s, follow step start path = some s ∧ goal s = true) ∧ path.length ≤ depth := by
  suffices all : ∀ d n layer, (∀ x ∈ layer, follow step start x.2.reverse = some x.1 ∧ x.2.length = n) → beamFrom moves step goal rank wide d layer = some path →
      (∃ s, follow step start path = some s ∧ goal s = true) ∧ path.length ≤ n+d by
    have := all depth 0 [(start,[])] (by simp [follow]) h
    simpa using this
  intro d
  induction d with
  | zero =>
    intro n layer ok found
    simp only [beamFrom,Option.map_eq_some_iff] at found
    obtain ⟨x,hit,rfl⟩ := found
    obtain ⟨a,b⟩ := ok x (List.mem_of_find?_eq_some hit)
    exact ⟨⟨x.1,a,by simpa using List.find?_some hit⟩,by simp [b]⟩
  | succ d ih =>
    intro n layer ok found
    simp only [beamFrom] at found
    split at found
    · rename_i x hit
      cases found
      obtain ⟨a,b⟩ := ok x (List.mem_of_find?_eq_some hit)
      exact ⟨⟨x.1,a,by simpa using List.find?_some hit⟩,by simp only [List.length_reverse,b]; omega⟩
    · have := ih (n+1) _ (grow_sound moves step ok) found
      exact ⟨this.1,by omega⟩
end Beam

/-! ## Local search over lists of choices -/

/-- The plans of a search. `near` gives small changes of a choice, such as the same tower on the next place. `ok` rejects plans that the game does not allow. -/
structure PlanSpace (A : Type) where
  choices : Array A
  least : Nat := 0
  most : Nat
  near : A → List A := fun _ => []
  ok : List A → Bool := fun _ => true

namespace PlanSpace
variable {A : Type} (p : PlanSpace A)

private def pick (l : Array A) (d : Dice) : Option A × Dice := let (k,d) := d.roll l.size; (l[k]?,d)

/-- Change one place of a plan: another choice, a near choice, two places exchanged, one choice more or one less. A change that breaks a limit gives the old plan. -/
def nudge (plan : List A) (d : Dice) : List A × Dice :=
  let (kind,d) := d.roll 5
  let (i,d) := d.roll plan.length
  let (j,d) := d.roll plan.length
  let (gap,d) := d.roll (plan.length+1)
  let (new,d) := pick p.choices d
  let (close,d) := pick (((plan[i]?).map p.near).getD []).toArray d
  let next := match kind with
    | 0 => match new with | some a => plan.set i a | none => plan
    | 1 => match close.or new with | some a => plan.set i a | none => plan
    | 2 => match plan[i]?,plan[j]? with | some a,some b => (plan.set i b).set j a | _,_ => plan
    | 3 => match new with | some a => plan.take gap ++ a :: plan.drop gap | none => plan
    | _ => plan.eraseIdx i
  (if p.least ≤ next.length ∧ next.length ≤ p.most ∧ p.ok next then next else plan,d)

/-- A plan by chance with a length between the limits. It can break `ok`. -/
def random (d : Dice) : List A × Dice :=
  let (n,d) := d.roll (p.most-p.least+1)
  (List.range (p.least+n)).foldl (fun (l,d) _ => let (a,d) := pick p.choices d; (a.toList ++ l,d)) ([],d)

/-- Take a plan if its loss is not greater. An equal plan lets the search walk over flat ground. -/
private def choose (best next : List A × Rat) : List A × Rat := if next.2 ≤ best.2 then next else best

/-- The plans of one round with their losses. -/
private def litter (loss : List A → Rat) (brood : Nat) (plan : List A) (seed workers : Nat) : List (List A × Rat) :=
  sweep brood (fun k =>
    let (n,d) := (Dice.ofSeed (seed+k)).roll 3
    let next := ((List.range (n+1)).foldl (fun (l,d) _ => p.nudge l d) (plan,d)).1
    (next,loss next)) workers

/-- One climb: each round tries `brood` plans that are one to three changes away. `workers` limits the parallel tasks. The search stops early at a loss of `enough` or less. -/
def climb (loss : List A → Rat) (rounds brood : Nat) (start : List A) (d : Dice) (workers : Nat := 8) (enough : Option Rat := none) : List A × Rat :=
  climbFrom (start,loss start) d rounds
where
  climbFrom (best : List A × Rat) (d : Dice) : Nat → List A × Rat
  | 0 => best
  | n+1 => if enough.any (best.2 ≤ ·) then best else climbFrom ((p.litter loss brood best.1 (d.roll 1000000007).1 workers).foldl choose best) (d.roll 2).2 n

/-- Search from `start` and then from `starts` plans by chance that `ok` accepts, and give the best plan with its loss. The best plan can be good only among its neighbors.
Give `enough` if a plan with this loss answers the question, for example zero. The search then stops there. -/
def seek (loss : List A → Rat) (rounds brood starts : Nat) (start : List A) (d : Dice := .ofSeed 0) (workers : Nat := 8) (enough : Option Rat := none) : List A × Rat :=
  more (p.climb loss rounds brood start d workers enough) (d.roll 2).2 starts
where
  more (best : List A × Rat) (d : Dice) : Nat → List A × Rat
  | 0 => best
  | n+1 => if enough.any (best.2 ≤ ·) then best else
    let r := p.random d
    more (if p.ok r.1 then choose best (p.climb loss rounds brood r.1 r.2 workers enough) else best) (r.2.roll 2).2 n

private theorem choose_le (a b : List A × Rat) : (choose a b).2 ≤ a.2 := by
  unfold choose; split
  · assumption
  · exact Rat.le_refl

private theorem foldl_choose_le (l : List (List A × Rat)) (a : List A × Rat) : (l.foldl choose a).2 ≤ a.2 := by
  induction l generalizing a with
  | nil => exact Rat.le_refl
  | cons b l ih => exact Rat.le_trans (ih _) (choose_le ..)

theorem climb_le (loss : List A → Rat) (rounds brood : Nat) (start : List A) (d : Dice) (workers : Nat) (enough : Option Rat := none) :
    (p.climb loss rounds brood start d workers enough).2 ≤ loss start := by
  suffices all : ∀ n best d, (climb.climbFrom p loss brood workers enough best d n).2 ≤ best.2 from all rounds (start,loss start) d
  intro n
  induction n with
  | zero => exact fun _ _ => Rat.le_refl
  | succ n ih =>
    intro best d
    rw [climb.climbFrom]
    split
    · exact Rat.le_refl
    · exact Rat.le_trans (ih _ _) (foldl_choose_le _ best)

/-- The search never gives a worse plan than its start. -/
theorem seek_le (loss : List A → Rat) (rounds brood starts : Nat) (start : List A) (d : Dice) (workers : Nat) (enough : Option Rat := none) :
    (p.seek loss rounds brood starts start d workers enough).2 ≤ loss start := by
  suffices all : ∀ n best d, (seek.more p loss rounds brood workers enough best d n).2 ≤ best.2 from Rat.le_trans (all starts _ _) (p.climb_le (enough := enough) ..)
  intro n
  induction n with
  | zero => exact fun _ _ => Rat.le_refl
  | succ n ih =>
    intro best d
    rw [seek.more]
    split
    · exact Rat.le_refl
    generalize p.random d = r
    refine Rat.le_trans (ih _ _) ?_
    by_cases h : p.ok r.1 = true
    · rw [ite_eq_left h]; exact choose_le best _
    · rw [ite_eq_right h]; exact Rat.le_refl
end PlanSpace

/-! ## The power of a search -/

/-- How many of `runs` seeds let the search find something, with the number of seeds. Run the same search on a version with the fault that you look for. Nine of ten finds make the claim "the search
finds none" worth something. Use seeds that no tuning has seen. -/
def powerOf (search : Nat → Bool) (runs : Nat) (first : Nat := 0) (workers : Nat := 8) : Nat × Nat :=
  ((sweep runs (fun k => search (first+k)) workers).countP id,runs)

/-- A claim that a search finds nothing: no find on the design, and finds for at least `share` of the seeds on the faulty version. The two answers name the part that fails. -/
structure Absence where
  finds : Nat
  power : Nat × Nat
  deriving Repr, DecidableEq

def absence (search faulty : Nat → Bool) (runs : Nat) (first : Nat := 0) (workers : Nat := 8) : Absence :=
  ⟨(powerOf search runs first workers).1,powerOf faulty runs first workers⟩
def Absence.holds (a : Absence) (share : Rat := 9/10) : Bool := a.finds = 0 && 0 < a.power.2 && a.power.2*share ≤ a.power.1

end Gamelib.Lab
