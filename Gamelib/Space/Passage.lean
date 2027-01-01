import Gamelib.Physics.Sweep.Basic
import Gamelib.Space.Passage.Basic
import Gamelib.Verification.Reachability.Search

/-! Find a shortest route for a fixed footprint and certify the result. A `FloorPlan` stands still. In a `PhasePlan` the walls
change from turn to turn, and boxes move during a turn. One search serves both. -/

namespace Gamelib

/-- Waiting takes one turn and leaves the anchor unchanged. -/
def GridMove.wait : GridMove := .east 0

/-- A floor whose walls depend on a phase. `update` receives the current phase, departure, move and arrival. Walls change after the
move and before the next turn. Each of the `obstacles` slides on a straight line between its anchors in successive phases and keeps its
size `extent`. -/
structure PhasePlan (Phase : Type) (Id : Type := Empty) where
  layout : Phase → FloorPlan
  update : Phase → Point2 → GridMove → Point2 → Phase
  obstacles : List Id := []
  extent : Id → Point2 := fun _ => (1,1)
  anchor : Phase → Id → Point2 := fun _ _ => (0,0)

namespace PhasePlan
variable {P I : Type}

/-- Use the phase modulo the period so repeated positions can close a search. -/
def periodic {n : Nat} [NeZero n] (layout : Fin n → FloorPlan) (obstacles : List I := []) (extent : I → Point2 := fun _ => (1,1))
    (anchor : Fin n → I → Point2 := fun _ _ => (0,0)) : PhasePlan (Fin n) I :=
  {layout, update := fun phase _ _ _ => phase + 1, obstacles, extent, anchor}

variable (plan : PhasePlan P I)

/-- Double all coordinates to represent half-cell centers without rounding. -/
def body (size p : Point2) : Motion.Body :=
  ⟨⟨size.1,size.2⟩,⟨2*(p.1 : Int)+size.1,2*(p.2 : Int)+size.2⟩⟩

def delta (p q : Point2) : Motion.Point :=
  (2*((q.1 : Int)-p.1),2*((q.2 : Int)-p.2))

/-- Entry and exit of the contact with an obstacle, as fractions of the turn. -/
def contact (size : Point2) (s t : P × Point2) (i : I) : Option (Rat × Rat) :=
  (body size s.2).sweep (delta s.2 t.2) (body (plan.extent i) (plan.anchor s.1 i))
    (delta (plan.anchor s.1 i) (plan.anchor t.1 i))

/-- All collisions in obstacle order, with entry and exit fractions of the turn. -/
def conflicts (size : Point2) (s t : P × Point2) : List (I × Rat × Rat) :=
  plan.obstacles.filterMap fun i => (plan.contact size s t i).map (i,·)

theorem mem_conflicts {size : Point2} {s t : P × Point2} {i : I} {times : Rat × Rat} :
    (i,times) ∈ plan.conflicts size s t ↔
      i ∈ plan.obstacles ∧ plan.contact size s t i = some times := by
  simp [conflicts,List.mem_filterMap]

/-- No obstacle overlaps the footprint strictly inside the turn. -/
def Clear (size : Point2) (s t : P × Point2) : Prop :=
  ∀ i ∈ plan.obstacles, ∀ u : Rat, 0 < u → u < 1 →
    ¬ (body size s.2).overlapAt (delta s.2 t.2) (body (plan.extent i) (plan.anchor s.1 i))
      (delta (plan.anchor s.1 i) (plan.anchor t.1 i)) u

/-- Short-circuit at the first collision during search. -/
def clear (size : Point2) (s t : P × Point2) : Bool :=
  plan.obstacles.all fun i => (plan.contact size s t i).isNone

theorem clear_iff (size : Point2) (s t : P × Point2) :
    plan.clear size s t ↔ plan.Clear size s t := by
  simp only [clear,List.all_eq_true,Clear]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have test (v : Option (Rat × Rat)) : v.isNone = true ↔ ¬ v.isSome = true := by
    cases v <;> simp
  simp [test,contact,Motion.Body.sweep_iff]

/-- The departure layout must clear the entire move, and no obstacle may touch the inside of the footprint during the turn. The new
layout must also have room for the footprint at the destination. -/
def advance (size : Point2) (s : P × Point2) (a : GridMove) : Option (P × Point2) := do
  let q ← (plan.layout s.1).advance size s.2 a
  let t := (plan.update s.1 s.2 a q,q)
  if (plan.layout t.1).fits size q && plan.clear size s t then some t else none

theorem advance_iff {size : Point2} {s t : P × Point2} {a : GridMove} :
    plan.advance size s a = some t ↔
      (plan.layout s.1).advance size s.2 a = some t.2 ∧
      plan.update s.1 s.2 a t.2 = t.1 ∧ (plan.layout t.1).fits size t.2 ∧ plan.Clear size s t := by
  cases t with
  | mk phase q =>
    cases h : (plan.layout s.1).advance size s.2 a <;> simp [advance,h,← clear_iff] <;> grind

/-- The footprint fits the layout and overlaps no obstacle while nothing moves. -/
def placed (size : Point2) (s : P × Point2) : Bool := (plan.layout s.1).fits size s.2 && plan.clear size s s

/-- Test a proposed path. The last placement must be free, also if the path is empty. -/
def follow (size : Point2) (s : P × Point2) (path : List GridMove) : Option (P × Point2) :=
  (path.foldlM (plan.advance size) s).filter (plan.placed size)

/-- Recover both layouts and the collision checks at any turn in a valid path. -/
theorem turn_on_path {size : Point2} {s t : P × Point2} {xs ys : List GridMove}
    {a : GridMove} (h : plan.follow size s (xs ++ a :: ys) = some t) :
    ∃ before after, xs.foldlM (plan.advance size) s = some before ∧
      (plan.layout before.1).advance size before.2 a = some after.2 ∧
      plan.update before.1 before.2 a after.2 = after.1 ∧
      (plan.layout after.1).fits size after.2 ∧ plan.Clear size before after ∧ plan.follow size after ys = some t := by
  unfold follow at h ⊢
  rw [List.foldlM_append] at h
  cases pre : xs.foldlM (plan.advance size) s with
  | none => simp [pre] at h
  | some before =>
    cases step : plan.advance size before a with
    | none => simp [pre,step] at h
    | some after =>
      obtain ⟨travel,update,fit,free⟩ := plan.advance_iff.mp step
      exact ⟨before,after,rfl,travel,update,fit,free,by simpa [pre,step] using h⟩

theorem periodic_arrival {n : Nat} [NeZero n] {layout : Fin n → FloorPlan} {obstacles : List I} {extent : I → Point2}
    {anchor : Fin n → I → Point2} {size : Point2} {s t : Fin n × Point2} {path : List GridMove}
    (h : (periodic layout obstacles extent anchor).follow size s path = some t) :
    t.1.val = (s.1.val + path.length) % n := by
  replace h := (Option.filter_eq_some_iff.mp h).1
  induction path generalizing s with
  | nil =>
    simp at h
    simp [h,Nat.mod_eq_of_lt t.1.isLt]
  | cons a rest ih =>
    cases step : (periodic layout obstacles extent anchor).advance size s a with
    | none => simp [step] at h
    | some r =>
      simp [step] at h
      have eq : s.1 + 1 = r.1 := (advance_iff _ |>.mp step).2.1
      have one : (1 : Fin n).val = 1 % n := rfl
      rw [ih h,← eq,Fin.val_add,one,Nat.add_mod_mod,Nat.mod_add_mod,List.length_cons,
        Nat.add_assoc,Nat.add_comm 1]

def system (size : Point2) (start : P × Point2) : System (P × Point2) GridMove Empty where
  initial := start
  step s a := (plan.advance size s a).map fun t => ⟨t,[]⟩

private def goal (size target : Point2) (s : P × Point2) := s.2 == target && plan.placed size s

def Traverses (size : Point2) (start : P × Point2) (target : Point2)
    (moves path : List GridMove) : Prop :=
  (∀ a ∈ path, a ∈ moves) ∧ ∃ phase, plan.follow size start path = some (phase,target)

private theorem reaches_iff (size : Point2) (start : P × Point2) (target : Point2)
    (moves path : List GridMove) :
    (plan.system size start).Reaches moves (plan.goal size target) path ↔
      plan.Traverses size start target moves path := by
  apply and_congr_right
  intro allowed
  clear allowed
  unfold System.replay
  suffices ∀ s, (∃ out, (plan.system size start).runFrom s path = some out ∧
      plan.goal size target out.state = true) ↔
      ∃ phase, plan.follow size s path = some (phase,target) from this start
  induction path with
  | nil =>
    rintro ⟨phase,p⟩
    simp [System.runFrom,goal,follow,Option.filter]
    grind
  | cons a rest ih =>
    intro s
    cases step : plan.advance size s a with
    | none => simp [System.runFrom,system,step,follow]
    | some t =>
      have eq : (plan.system size start).step s a = some ⟨t,[]⟩ := by simp [system,step]
      have tail : plan.follow size s (a :: rest) = plan.follow size t rest := by simp [follow,step]
      simp only [tail,← ih t]
      cases run : (plan.system size start).runFrom t rest <;> simp [System.runFrom,eq,run]

/-- Minimize the number of moves. Accept any arrival phase. Include `GridMove.wait` in `moves` to allow waiting. -/
def route [BEq P] [Hashable P] (size : Point2) (start : P × Point2) (target : Point2)
    (moves : List GridMove) (limit : Nat) :=
  (plan.system size start).findRoute moves limit (plan.goal size target)

theorem route_sound [BEq P] [Hashable P] [LawfulBEq P] {size target : Point2} {start : P × Point2}
    {moves : List GridMove} {limit : Nat} {result : RouteResult GridMove}
    (h : plan.route size start target moves limit = result) :
    RouteResult.Spec (plan.Traverses size start target moves) limit result := by
  have ok := (plan.system size start).findRoute_sound (actions := moves)
    (goal := plan.goal size target) (limit := limit) h
  exact RouteResult.Spec.transfer ok (plan.reaches_iff size start target moves)

end PhasePlan

namespace FloorPlan
variable (plan : FloorPlan)

/-- A floor that never changes. -/
def still : PhasePlan Unit := {layout := fun _ => plan, update := fun _ _ _ _ => ()}

private theorem still_advance (size p : Point2) (a : GridMove) :
    plan.still.advance size ((),p) a = (plan.advance size p a).map ((),·) := by
  cases h : plan.advance size p a with
  | none => simp [PhasePlan.advance,still,h]
  | some q => simp [PhasePlan.advance,still,h,PhasePlan.clear,plan.fits_between h (r := q) (by omega) (by omega)]

private theorem still_follow (size p : Point2) (path : List GridMove) :
    plan.still.follow size ((),p) path = (plan.follow size p path).map ((),·) := by
  induction path generalizing p with
  | nil => simp [PhasePlan.follow,follow,PhasePlan.placed,PhasePlan.clear,still,Option.filter]
  | cons a rest ih =>
    have one := plan.still_advance size p a
    cases h : plan.advance size p a with
    | none => simp [PhasePlan.follow,follow,one,h]
    | some q => simpa [PhasePlan.follow,follow,one,h] using ih q

/-- Minimize the number of moves. Invalid endpoints rule out a route at any depth. -/
def route (size start target : Point2) (moves : List GridMove) (limit : Nat) :=
  if plan.fits size start && plan.fits size target then plan.still.route size ((),start) target moves limit else .unreachable

def Traverses (size start target : Point2) (moves path : List GridMove) : Prop :=
  (∀ a ∈ path, a ∈ moves) ∧ plan.follow size start path = some target

def RouteSpec (size start target : Point2) (moves : List GridMove) (limit : Nat) :
    RouteResult GridMove → Prop :=
  RouteResult.Spec (plan.Traverses size start target moves) limit

theorem route_sound {size start target : Point2} {moves : List GridMove} {limit : Nat}
    {result : RouteResult GridMove} (h : plan.route size start target moves limit = result) :
    plan.RouteSpec size start target moves limit result := by
  unfold route at h
  split at h
  · exact RouteResult.Spec.transfer (plan.still.route_sound h) fun path => by
      simp [PhasePlan.Traverses,Traverses,still_follow]
  · rename_i invalid
    subst result
    intro path hit
    apply invalid
    simpa only [Bool.and_eq_true] using plan.follow_endpoints hit.2

theorem unreachable_larger {small big start target : Point2} {moves : List GridMove}
    {limit : Nat} (h : plan.route small start target moves limit = .unreachable)
    (w : 0 < small.1 ∧ small.1 ≤ big.1) (t : 0 < small.2 ∧ small.2 ≤ big.2) :
    ∀ path, ¬ plan.Traverses big start target moves path :=
  fun path hit => plan.route_sound h path ⟨hit.1,plan.follow_smaller w t hit.2⟩

end FloorPlan
end Gamelib
