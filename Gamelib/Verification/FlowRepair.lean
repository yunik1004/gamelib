import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.SublistCost
import Gamelib.Space.Reverse
import Gamelib.Verification.Flow

/-!
# Add escape routes to a first-match transition table

Choose from proposed rows without changing existing moves. Each trial checks every
reachable state, including states that the proposed rows make reachable.
-/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Appending rows preserves the destination of every previously accepted move. -/
theorem step_append_of_some (extra : Transitions S A) {s t : S} {a : A}
    (h : edges.step s a = some t) : (edges ++ extra).step s a = some t := by
  unfold step at *
  rw [List.find?_append]
  cases he : edges.find? (fun e => e.source == s && e.action == a) <;>
    simp [he] at h ⊢
  exact h

/-- Any previously accepted input sequence still ends at the same state. -/
theorem follow_append_rows (extra : Transitions S A) {s t : S} {xs : List A}
    (h : edges.follow s xs = some t) : (edges ++ extra).follow s xs = some t := by
  induction xs generalizing s with
  | nil => exact h
  | cons a rest ih =>
    cases ha : edges.step s a with
    | none => simp [follow,ha] at h
    | some u =>
      have tail := ih (s := u) (by simpa [follow,ha] using h)
      simpa [follow,edges.step_append_of_some extra ha] using tail

/-- Every accepted trace admits a continuation to a goal, possibly with no more inputs. -/
def Recoverable (start : S) (goals : List S) : Prop :=
  ∀ xs s, edges.follow start xs = some s →
    ∃ ys t, t ∈ goals ∧ edges.follow start (xs ++ ys) = some t

theorem not_recoverable_no_goals (start : S) : ¬ edges.Recoverable start [] := by
  intro ok
  obtain ⟨_,_,h,_⟩ := ok [] start rfl
  contradiction

variable [Hashable S] [Hashable A] (start : S) (goals : List S) (candidates : Transitions S A)
  (cost : Edge S A → Nat) (budget : Nat)

omit [Hashable S] [Hashable A] in
private theorem goalCandidate {rows : Transitions S A} (sub : rows.Sublist candidates)
    (ok : (edges ++ rows).Recoverable start goals) :
    Transitions.hasGoalCandidate (edges ++ candidates) start goals := by
  obtain ⟨xs,t,goal,hit⟩ := ok [] start rfl
  exact hasGoalCandidate_of_follow _ (List.Sublist.append (List.Sublist.refl edges) sub).subset hit goal

private def passes (extra : Transitions S A) :=
  ((edges ++ extra).audit [] start goals).stranded.isEmpty

private theorem passes_iff (extra : Transitions S A) :
    edges.passes start goals extra = true ↔ (edges ++ extra).Recoverable start goals :=
  List.isEmpty_iff.trans ((edges ++ extra).stranded_eq_nil_iff_follow [] start goals)

/-- Return the cheapest subsequence to append within the inclusive budget.
On equal costs, skip the earliest differing candidate. An empty result list means
the original table already works. A missing result means no affordable repair exists. -/
def repairEscapes? : Option (Transitions S A) :=
  if !Transitions.hasGoalCandidate (edges ++ candidates) start goals then none else
    SublistCost.cheapest? cost candidates (edges.passes start goals) budget

/-- The returned rows restore recovery after every accepted trace and minimize total cost.
Failure excludes every affordable subsequence, including the empty one. -/
theorem repairEscapes_spec :
    match edges.repairEscapes? start goals candidates cost budget with
    | none => ∀ rows, rows.Sublist candidates → (edges ++ rows).Recoverable start goals →
        budget < (rows.map cost).sum
    | some rows => rows.Sublist candidates ∧ (edges ++ rows).Recoverable start goals ∧
        (rows.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist candidates → (edges ++ other).Recoverable start goals →
          (rows.map cost).sum ≤ (other.map cost).sum := by
  have h := SublistCost.cheapest_spec cost candidates (edges.passes start goals) budget
  unfold repairEscapes?
  by_cases missing : (!Transitions.hasGoalCandidate (edges ++ candidates) start goals) = true
  · rw [ite_eq_left missing]
    intro rows sub ok
    simp [edges.goalCandidate start goals candidates sub ok] at missing
  rw [ite_eq_right missing]
  cases he : SublistCost.cheapest? cost candidates (edges.passes start goals) budget <;>
    rw [he] at h <;> simpa only [passes_iff] using h

theorem repairEscapes_empty_iff :
    edges.repairEscapes? start goals candidates cost budget = some [] ↔
      edges.Recoverable start goals := by
  constructor
  · intro h
    have spec := edges.repairEscapes_spec start goals candidates cost budget
    rw [h] at spec
    simpa using spec.2.1
  · intro ok
    unfold repairEscapes?
    split
    · rename_i empty
      have hit := edges.goalCandidate start goals candidates (List.nil_sublist candidates) (by simpa using ok)
      simp [hit] at empty
    apply SublistCost.cheapest_empty
    exact (edges.passes_iff start goals []).mpr (by simpa using ok)

theorem repairEscapes_none_iff :
    edges.repairEscapes? start goals candidates cost budget = none ↔
      ∀ rows, rows.Sublist candidates → (rows.map cost).sum ≤ budget →
        ¬ (edges ++ rows).Recoverable start goals := by
  have spec := edges.repairEscapes_spec start goals candidates cost budget
  cases h : edges.repairEscapes? start goals candidates cost budget <;> rw [h] at spec
  · exact ⟨fun _ rows sub le ok => Nat.not_lt_of_ge le (spec rows sub ok),fun _ => rfl⟩
  · exact ⟨fun e => by contradiction,fun no => absurd spec.2.1 (no _ spec.1 spec.2.2.1)⟩

/-! Rule out impossible escapes before comparing the costs of proposed repairs. -/

private def eligible (idx : Index S A) (e : Edge S A) :=
  (idx.step e.source e.action).isNone && decide (cost e ≤ budget)

private def possible (idx : Index S A) : Network S :=
  let targets := groupValuesByKey Edge.source Edge.target candidates
  ⟨fun s => idx.effective.neighbors s ++ targets.getD s []⟩

private def domain :=
  distinctFirst (start :: edges.map Edge.target ++ candidates.map Edge.target)

private def blockedWith (idx : Index S A) : List S :=
  let net := possible candidates idx
  let stuck := Std.HashSet.ofList (net.cannotReach (edges.domain start candidates) goals)
  (Internal.regionFrom edges idx start).filter stuck.contains

/-- Originally reachable states with no route even if all individually affordable
proposals for unbound inputs could coexist. The order follows `reachableStates`.
An empty list does not guarantee an affordable repair. -/
def blockedEscapes : List S :=
  let idx := edges.index
  edges.blockedWith start goals (candidates.filter (eligible cost budget idx)) idx

private theorem mem_possible (s t : S) :
    t ∈ (possible candidates edges.index).neighbors s ↔
      t ∈ edges.effective.neighbors s ∨
        ∃ e ∈ candidates, e.source = s ∧ e.target = t := by
  simp [possible,groupValuesByKey_lookup,List.mem_map]
  grind

private theorem closed_possible (s : S) (_ : s ∈ edges.domain start candidates)
    (t : S) (h : t ∈ (possible candidates edges.index).neighbors s) :
    t ∈ edges.domain start candidates := by
  rw [mem_possible] at h
  simp only [domain,distinctFirst_eq,List.mem_eraseDups,List.mem_append,List.mem_cons,List.mem_map]
  rcases h with step | ⟨e,he,_,rfl⟩
  · obtain ⟨a,ha⟩ := (edges.mem_effective s t).mp step
    obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .inl (.inr ⟨e,List.mem_of_find?_eq_some found,rfl⟩)
  · exact .inr ⟨e,he,rfl⟩

private theorem possible_path {rows : Transitions S A} (sub : rows.Sublist candidates)
    (cheap : (rows.map cost).sum ≤ budget) {s t : S}
    (run : PathTo (edges ++ rows).effective.neighbors s t) :
    PathTo (possible (candidates.filter (eligible cost budget edges.index)) edges.index).neighbors s t := by
  induction run with
  | here => exact .here _
  | @step x y z h _ ih =>
    refine .step ((edges.mem_possible _ x y).mpr ?_) ih
    obtain ⟨a,ha⟩ := ((edges ++ rows).mem_effective x y).mp h
    rw [step_append] at ha
    cases old : edges.step x a with
    | some u =>
      simp [old] at ha
      exact .inl ((edges.mem_effective x y).mpr ⟨a,ha ▸ old⟩)
    | none =>
      have selected : rows.step x a = some y := by simpa [old] using ha
      obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp selected
      have key := List.find?_some found
      simp at key
      have mem := List.mem_of_find?_eq_some found
      refine .inr ⟨e,List.mem_filter.mpr ⟨sub.subset mem,?_⟩,key.1,rfl⟩
      simp [eligible,key.1,key.2,old]
      obtain ⟨left,right,eq⟩ := List.append_of_mem mem
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at cheap
      omega

/-- A blocked state rules out every candidate subsequence within the budget. -/
theorem blockedEscapes_sound (h : edges.blockedEscapes start goals candidates cost budget ≠ []) :
    edges.repairEscapes? start goals candidates cost budget = none := by
  apply (edges.repairEscapes_none_iff start goals candidates cost budget).mpr
  intro rows sub cheap ok
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ h
  have region := Internal.regionFrom_eq edges start
  simp [blockedEscapes,blockedWith,region] at hs
  obtain ⟨path,hit⟩ := (edges.mem_reachableStates start s).mp hs.1
  obtain ⟨rest,t,goal,run⟩ := ok path s (edges.follow_append_rows rows hit)
  rw [follow_append,edges.follow_append_rows rows hit] at run
  have escape := ((edges ++ rows).path_iff_follow s t).mpr ⟨rest,run⟩
  have stuck := (Network.mem_cannotReach _ _ (edges.closed_possible start
      (candidates.filter (eligible cost budget edges.index)))
    goals s).mp hs.2
  exact stuck.2 ⟨t,goal,edges.possible_path candidates cost budget sub cheap escape⟩

-- The original binding wins regardless of where the proposal occurs.
omit [Hashable S] [Hashable A] in
private theorem ignore_bound (e : Edge S A) (bound : edges.step e.source e.action ≠ none)
    (before after : Transitions S A) :
    (edges ++ (before ++ e :: after)).step = (edges ++ (before ++ after)).step := by
  funext s a
  simp only [step_append]
  cases old : edges.step s a with
  | some t => rfl
  | none =>
    have miss : ¬ (e.source = s ∧ e.action = a) := by
      rintro ⟨rfl,rfl⟩
      contradiction
    have skip : step (e :: after) s a = after.step s a := by
      simp [step,miss]
    rw [skip]

private theorem drop_ineligible (e : Edge S A)
    (skip : eligible cost budget edges.index e = false) (cheap : cost e ≤ budget)
    (before after : Transitions S A)
    (ok : ((edges ++ (before ++ e :: after)).audit [] start goals).stranded.isEmpty) :
    ((edges ++ (before ++ after)).audit [] start goals).stranded.isEmpty := by
  have bound : edges.step e.source e.action ≠ none := by
    intro h
    simp [eligible,h,cheap] at skip
  rw [List.isEmpty_iff,stranded_eq_nil_iff_follow] at ok ⊢
  unfold follow at ok ⊢
  rw [edges.ignore_bound e bound before after] at ok
  exact ok

-- Return an empty repair if the original table works. Otherwise reject blocked states and search only
-- individually affordable proposals for inputs that the original table does not bind.
private def repairIndexed? : Option (Transitions S A) :=
  if (edges.audit [] start goals).stranded.isEmpty then some [] else
  let idx := edges.index
  let extra := candidates.filter (eligible cost budget idx)
  if (edges.blockedWith start goals extra idx).isEmpty then
    SublistCost.cheapest? cost extra
      (fun rows => !rows.isEmpty && ((edges ++ rows).audit [] start goals).stranded.isEmpty) budget
  else none

@[csimp] private theorem repairEscapes_eq_indexed : @repairEscapes? = @repairIndexed? := by
  funext S A _ _ edges _ _ start goals candidates cost budget
  symm
  unfold repairIndexed?
  split
  · rename_i clean
    rw [List.isEmpty_iff,stranded_eq_nil_iff_follow] at clean
    exact ((edges.repairEscapes_empty_iff start goals candidates cost budget).mpr clean).symm
  rename_i failed
  dsimp only
  split
  · have skipEmpty :
        (fun rows : Transitions S A =>
          !rows.isEmpty && ((edges ++ rows).audit [] start goals).stranded.isEmpty) =
        (fun rows => ((edges ++ rows).audit [] start goals).stranded.isEmpty) := by
      funext rows
      cases rows <;> simp [failed]
    rw [skipEmpty]
    rw [SublistCost.cheapest_filter cost candidates _ budget _ (fun e _ =>
      edges.drop_ineligible start goals cost budget e)]
    unfold repairEscapes?
    split
    · rename_i no
      have spec := SublistCost.cheapest_spec cost candidates
        (fun rows => ((edges ++ rows).audit [] start goals).stranded.isEmpty) budget
      split at spec
      · assumption
      · rename_i rows result
        have ok := ((edges ++ rows).stranded_eq_nil_iff_follow [] start goals).mp
          (List.isEmpty_iff.mp spec.2.1)
        obtain ⟨xs,t,goal,hit⟩ := ok [] start rfl
        have sub := (List.Sublist.append (List.Sublist.refl edges) spec.1).subset
        simp [hasGoalCandidate_of_follow _ sub hit goal] at no
    · rfl
  · rename_i blocked
    exact (edges.blockedEscapes_sound start goals candidates cost budget
      (by simpa only [blockedEscapes,List.isEmpty_iff] using blocked)).symm

end Gamelib.Transitions
