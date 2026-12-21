import Gamelib.Simulation.Dynamics.Basic

/-! Test a sequence of game inputs. Keep the source key for each expected response. -/

namespace Gamelib

/-- Use `none` for an input that the game must reject. Use `some` for the
expected observation after an accepted input. Keys can repeat. -/
structure StepCheck (K A V : Type) where
  key : K
  input : A
  expected : Option V
  deriving Repr, DecidableEq

namespace StepCheck

/-- The index starts at zero. The row contains the expected observation. -/
structure Failure (K A V : Type) where
  index : Nat
  row : StepCheck K A V
  actual : Option V
  deriving Repr, DecidableEq

variable {K A V : Type}

/-- Keep only the inputs that the game must accept. -/
def accepted (rows : List (StepCheck K A V)) : List A :=
  rows.filterMap fun r => r.expected.map fun _ => r.input

end StepCheck

namespace System
variable {S A E K V : Type} [DecidableEq V] (game : System S A E)
  (observe : Change S E → V)

/-- Use an existing partial update as a system. A successful update emits
no signals. A failed update rejects the input. -/
def ofPartial (initial : S) (update : S → A → Option S) : System S A Empty :=
  ⟨initial, fun s a => (update s a).map fun t => ⟨t, []⟩⟩

/-- The endpoint agrees with the optional result of the original fold. -/
theorem endpoint_ofPartial (initial : S) (update : S → A → Option S) (start : S)
    (inputs : List A) :
    (ofPartial initial update).endpoint start inputs = inputs.foldlM update start := by
  induction inputs generalizing start with
  | nil => rfl
  | cons a tail ih =>
    simp only [endpoint, List.foldlM_cons]
    cases h : update start a with
    | none => simp [ofPartial, h]
    | some s => simpa [ofPartial, h] using ih s

/-- Accept each new key once. Prepend it to the history and emit no signals.
Reject a key already in the history. Keep the supplied history unchanged,
including any duplicates. Each input scans the history for its key. -/
def recordOnce (K : Type) [BEq K] (seen : List K := []) : System (List K) K Empty :=
  ofPartial seen fun ids key => if ids.contains key then none else some (key :: ids)

/-- A branch succeeds exactly when its keys are distinct and absent from
the starting history. The most recent key comes first in the result. -/
theorem endpoint_recordOnce_iff [BEq K] [LawfulBEq K] (initial seen inputs result : List K) :
    (recordOnce K initial).endpoint seen inputs = some result ↔
      inputs.Nodup ∧ (∀ k ∈ inputs, k ∉ seen) ∧ result = inputs.reverse ++ seen := by
  induction inputs generalizing seen with
  | nil => simp [endpoint, eq_comm]
  | cons k ks ih =>
    by_cases h : k ∈ seen
    · simp [endpoint, recordOnce, ofPartial, h]
    · simp [endpoint, recordOnce, ofPartial, h, List.nodup_cons]
      specialize ih (k :: seen)
      unfold recordOnce ofPartial at ih
      grind

/-- Require acceptance up to the given zero-based index and rejection at
that index. Ignore later inputs. An out-of-range index fails the test. -/
def rejectsAtFrom (start : S) (inputs : List A) (index : Nat) : Bool :=
  match inputs[index]? with
  | none => false
  | some a => (game.endpoint start (inputs.take index)).any fun t => (game.step t a).isNone

/-- Check the first rejected input from the initial state. -/
def rejectsAt (inputs : List A) (index : Nat) : Bool :=
  game.rejectsAtFrom game.initial inputs index

/-- Require a nonempty path that fails only on the last input. -/
def rejectsLast (inputs : List A) : Bool :=
  game.rejectsAt inputs (inputs.length - 1)

theorem rejectsAtFrom_iff (start : S) (inputs : List A) (index : Nat) :
    game.rejectsAtFrom start inputs index ↔ ∃ a t, inputs[index]? = some a ∧
      game.endpoint start (inputs.take index) = some t ∧ game.step t a = none := by
  unfold rejectsAtFrom
  cases inputs[index]? <;> cases game.endpoint start (inputs.take index) <;> simp

theorem rejectsLast_append_iff (inputs : List A) (a : A) :
    game.rejectsLast (inputs ++ [a]) ↔ ∃ t,
      game.endpoint game.initial inputs = some t ∧ game.step t a = none := by
  simp [rejectsLast, rejectsAt, rejectsAtFrom_iff]

private def scanChecks (i : Nat) (s : S) :
    List (StepCheck K A V) → Except (StepCheck.Failure K A V) S
  | [] => .ok s
  | row :: rest =>
    let result := game.step s row.input
    let actual := result.map observe
    if actual = row.expected then
      scanChecks (i+1) ((result.map Change.state).getD s) rest
    else .error ⟨i,row,actual⟩

/-- Check a branch from a saved state. Count rows from zero in this branch.
An empty branch returns the supplied state. -/
def checkStepsFrom (start : S) (rows : List (StepCheck K A V)) :=
  game.scanChecks observe 0 start rows

/-- Compare each response with its row. Observe the new state and the signals
of that step. An expected rejection leaves the state unchanged. Return the
first mismatch or the final state. An empty list returns the initial state. -/
def checkSteps (rows : List (StepCheck K A V)) :=
  game.checkStepsFrom observe game.initial rows

private theorem scanChecks_ok {i : Nat} {s t : S} {rows : List (StepCheck K A V)}
    (ok : game.scanChecks observe i s rows = .ok t) :
    game.endpoint s (StepCheck.accepted rows) = some t := by
  induction rows generalizing i s with
  | nil => simp [scanChecks] at ok; subst t; rfl
  | cons row rest ih =>
    simp only [scanChecks] at ok
    split at ok
    · rename_i eq
      simp only [StepCheck.accepted,List.filterMap_cons,← eq]
      cases h : game.step s row.input with
      | none => rw [h] at ok; exact ih ok
      | some c =>
        rw [h] at ok
        simpa [endpoint,h,StepCheck.accepted] using ih ok
    · contradiction

/-- Replay the accepted inputs from the same saved state to reach the checked result. -/
theorem checkStepsFrom_ok {rows : List (StepCheck K A V)} {s t : S}
    (ok : game.checkStepsFrom observe s rows = .ok t) :
    game.endpoint s (StepCheck.accepted rows) = some t :=
  game.scanChecks_ok observe ok

theorem checkSteps_ok {rows : List (StepCheck K A V)} {t : S}
    (ok : game.checkSteps observe rows = .ok t) :
    game.endpoint game.initial (StepCheck.accepted rows) = some t :=
  game.scanChecks_ok observe ok

private theorem scanChecks_error {i : Nat} {s : S} {rows : List (StepCheck K A V)}
    {f : StepCheck.Failure K A V} (bad : game.scanChecks observe i s rows = .error f) :
    ∃ pre post t, rows = pre ++ f.row :: post ∧ f.index = i + pre.length ∧
      game.scanChecks observe i s pre = .ok t ∧
      (game.step t f.row.input).map observe = f.actual ∧ f.actual ≠ f.row.expected := by
  induction rows generalizing i s with
  | nil => contradiction
  | cons row rest ih =>
    simp only [scanChecks] at bad
    split at bad
    · rename_i eq
      obtain ⟨pre,post,t,rfl,idx,ok,hit,ne⟩ := ih bad
      refine ⟨row::pre,post,t,rfl,by simp; omega,?_,hit,ne⟩
      simp only [scanChecks,eq,ite_true,ok]
    · rename_i ne
      cases bad
      exact ⟨[],rest,s,rfl,rfl,rfl,rfl,ne⟩

/-- All earlier rows passed. The next response differs from the expected
observation at the reported index. -/
theorem checkStepsFrom_error {s : S} {rows : List (StepCheck K A V)} {f : StepCheck.Failure K A V}
    (bad : game.checkStepsFrom observe s rows = .error f) :
    ∃ pre post t, rows = pre ++ f.row :: post ∧ f.index = pre.length ∧
      game.checkStepsFrom observe s pre = .ok t ∧
      (game.step t f.row.input).map observe = f.actual ∧ f.actual ≠ f.row.expected := by
  simpa only [checkStepsFrom,Nat.zero_add] using game.scanChecks_error observe bad

/-- All earlier rows passed. The next response differs from the expected
observation at the reported index. -/
theorem checkSteps_error {rows : List (StepCheck K A V)} {f : StepCheck.Failure K A V}
    (bad : game.checkSteps observe rows = .error f) :
    ∃ pre post t, rows = pre ++ f.row :: post ∧ f.index = pre.length ∧
      game.checkSteps observe pre = .ok t ∧
      (game.step t f.row.input).map observe = f.actual ∧ f.actual ≠ f.row.expected := by
  exact game.checkStepsFrom_error observe bad

end System
end Gamelib
