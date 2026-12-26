import Gamelib.Core.StableSort
import Gamelib.Simulation.Dynamics.Basic

/-! Fix the order of a turn. Resolve each action against the opening and current states. -/

namespace Gamelib

/-- Lower phases act first. Higher speeds act first within a phase. -/
structure Initiative where
  phase : Nat
  speed : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace Initiative
variable {S A C E : Type}

/-- Use the input order to break ties. -/
def before (x y : Initiative) : Bool :=
  x.phase < y.phase || (x.phase == y.phase && x.speed ≥ y.speed)

/-- Supply actions in tie order. Give actions a common speed to ignore speed in a phase. -/
def schedule (key : A → Initiative) (orders : List A) : List A :=
  orders.mergeSort fun x y => before (key x) (key y)

theorem schedule_perm (key : A → Initiative) (orders : List A) :
    (schedule key orders).Perm orders := List.mergeSort_perm ..

theorem schedule_ordered (key : A → Initiative) (orders : List A) :
    (schedule key orders).Pairwise (fun x y => before (key x) (key y) = true) := by
  apply List.pairwise_mergeSort <;> simp [before] <;> grind

theorem schedule_ties (key : A → Initiative) (orders : List A)
    (tie : ∀ x ∈ orders, ∀ y ∈ orders, key x = key y) : schedule key orders = orders := by
  apply List.mergeSort_of_pairwise
  induction orders with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons (fun y hy => ?_) (ih fun a ha b hb => tie a (by simp [ha]) b (by simp [hb]))
    simp [tie x (by simp) y (by simp [hy]),before]

/-- Actions with the same phase and speed keep their relative order. -/
theorem schedule_stable (key : A → Initiative) (orders : List A) (rank : Initiative) :
    (schedule key orders).filter (fun a => key a == rank) =
      orders.filter (fun a => key a == rank) := by
  unfold schedule
  rw [filter_mergeSort]
  · apply schedule_ties
    intro a ha b hb
    simp at ha hb
    exact ha.2.trans hb.2.symm
  all_goals simp [before] <;> grind

inductive Outcome (C E : Type) where
  | applied (signals : List E)
  | canceled (reason : C)
  | stopped
  deriving Repr, DecidableEq

/-- Resolve one scheduled action. Cancellation leaves the current state intact.
The `act` arguments are the opening state, current state and action. -/
def step (stop : S → Bool) (act : S → S → A → Except C (Change S E))
    (opening current : S) (a : A) : S × Outcome C E :=
  if stop current then (current,.stopped)
  else match act opening current a with
    | .error reason => (current,.canceled reason)
    | .ok c => (c.state,.applied c.signals)

theorem step_canceled_iff (stop : S → Bool) (act : S → S → A → Except C (Change S E))
    (opening current : S) (a : A) (reason : C) :
    step stop act opening current a = (current,.canceled reason) ↔
      stop current = false ∧ act opening current a = .error reason := by
  cases s : stop current <;> cases h : act opening current a <;> simp [step,s,h]

private def run (stop : S → Bool) (act : S → S → A → Except C (Change S E))
    (opening current : S) (rev : List (A × Outcome C E)) :
    List A → Change S (A × Outcome C E)
  | [] => ⟨current,rev.reverse⟩
  | a :: rest =>
    let r := step stop act opening current a
    run stop act opening r.1 ((a,r.2)::rev) rest

/-- Resolve a list of committed actions. Compute the schedule from the opening state.
Check eligibility in `act` against either state. Use the current state for effects.
Return one log row per action. Once `stop` succeeds, mark all remaining rows as stopped. -/
def resolve (key : S → A → Initiative) (stop : S → Bool)
    (act : S → S → A → Except C (Change S E)) (opening : S) (orders : List A) :=
  run stop act opening opening [] (schedule (key opening) orders)

theorem resolve_schedule (key : S → A → Initiative) (stop : S → Bool)
    (act : S → S → A → Except C (Change S E)) (opening : S) (orders : List A) :
    (resolve key stop act opening orders).signals.map Prod.fst = schedule (key opening) orders := by
  have aux (s : S) (rev : List (A × Outcome C E)) (xs : List A) :
      (run stop act opening s rev xs).signals.map Prod.fst =
        rev.reverse.map Prod.fst ++ xs := by
    induction xs generalizing s rev with
    | nil => simp [run]
    | cons a tail ih => simp [run,ih]
  simp [resolve,aux]

theorem resolve_stopped (key : S → A → Initiative) (stop : S → Bool)
    (act : S → S → A → Except C (Change S E)) (opening : S) (orders : List A)
    (done : stop opening) :
    resolve key stop act opening orders =
      ⟨opening,(schedule (key opening) orders).map fun a => (a,.stopped)⟩ := by
  have aux (rev : List (A × Outcome C E)) (xs : List A) :
      run stop act opening opening rev xs =
        ⟨opening,rev.reverse ++ xs.map fun a => (a,.stopped)⟩ := by
    induction xs generalizing rev with
    | nil => simp [run]
    | cons a tail ih => simp [run,step,done,ih]
  simp [resolve,aux]

end Initiative
end Gamelib
