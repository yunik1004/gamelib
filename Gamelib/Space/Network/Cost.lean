import Gamelib.Logic.Ranking
import Gamelib.Space.Route

/-! Update state along directed routes and compare the costs of proposed routes. -/

namespace Gamelib.Network
variable {S : Type} [DecidableEq S] (g : Network S)

variable {A : Type}

/-- Apply `step state from to` once per directed edge, in order.
Omit the start from `steps`. An empty route returns the start and initial state.
The first missing edge stops the check with `none`. -/
def foldRoute? (start : S) (steps : List S) (initial : A) (step : A → S → S → A) :
    Option (S × A) :=
  match steps with
  | [] => some (start,initial)
  | t :: rest =>
    if t ∈ g.neighbors start then foldRoute? t rest (step initial start t) step else none

/-- The update preserves both the endpoint and the failure condition of `follow`. -/
theorem foldRoute?_fst (start : S) (steps : List S) (initial : A) (step : A → S → S → A) :
    (g.foldRoute? start steps initial step).map Prod.fst = g.follow start steps := by
  induction steps generalizing start initial with
  | nil => rfl
  | cons t rest ih =>
    by_cases edge : t ∈ g.neighbors start <;> simp [foldRoute?,follow,edge,ih]

/-- Pass the endpoint and state of the first route to the second route. -/
theorem foldRoute?_append (start : S) (xs ys : List S) (initial : A) (step : A → S → S → A) :
    g.foldRoute? start (xs ++ ys) initial step =
      (g.foldRoute? start xs initial step).bind fun p => g.foldRoute? p.1 ys p.2 step := by
  induction xs generalizing start initial with
  | nil => rfl
  | cons t rest ih =>
    by_cases edge : t ∈ g.neighbors start <;> simp [foldRoute?,edge,ih]

private def priced (cost : S → S → Nat) (start : S) (paid : Nat) (steps : List S) :=
  g.foldRoute? start steps paid fun n a b => n + cost a b

private theorem priced_eq (cost : S → S → Nat) (start : S) (paid : Nat) (steps : List S) :
    g.priced cost start paid steps =
      (g.follow start steps).map fun finish =>
        (finish,paid + (((start :: steps).zip steps).map (Function.uncurry cost)).sum) := by
  unfold priced
  induction steps generalizing start paid with
  | nil => simp [foldRoute?,follow]
  | cons t rest ih =>
    by_cases step : t ∈ g.neighbors start <;>
      simp [foldRoute?,follow,step,ih,Nat.add_assoc]

/-- Sum the cost of each directed edge in order. Omit the start from `steps`.
An empty route costs zero. The first missing edge stops the check with `none`. -/
def routeCost? (start : S) (steps : List S) (cost : S → S → Nat) : Option Nat :=
  (g.priced cost start 0 steps).map Prod.snd

/-- The cost exists exactly when replay succeeds. Include every repeated crossing. -/
theorem routeCost?_eq (start : S) (steps : List S) (cost : S → S → Nat) :
    g.routeCost? start steps cost =
      (g.follow start steps).map fun _ =>
        (((start :: steps).zip steps).map (Function.uncurry cost)).sum := by
  simp [routeCost?,priced_eq,Function.comp_def]

private def candidate (start : S) (target : S → Bool) (cost : S → S → Nat)
    (steps : List S) : Option (List S × Nat) :=
  ((g.priced cost start 0 steps).filter (fun p => target p.1)).map (fun p => (steps,p.2))

private theorem candidate_eq (start : S) (target : S → Bool) (cost : S → S → Nat)
    (path steps : List S) (amount : Nat) :
    g.candidate start target cost path = some (steps,amount) ↔
      path = steps ∧ g.routeCost? start steps cost = some amount ∧
        ∃ finish, g.follow start steps = some finish ∧ target finish := by
  by_cases h : path = steps
  · subst path
    cases e : g.follow start steps with
    | none => simp [candidate,priced_eq,e]
    | some u =>
      cases t : target u <;> simp [candidate,priced_eq,e,t,routeCost?_eq,and_assoc]
  · simp [candidate,h,Option.map_eq_some_iff]

/-- Select the first least-cost route that ends at a target. Check only the supplied
candidates. Skip blocked routes and other destinations. Return `none` if none qualify.
An empty route qualifies when the start is a target. A cost of zero is valid. -/
def cheapestRoute? (start : S) (target : S → Bool) (candidates : List (List S))
    (cost : S → S → Nat) : Option (List S × Nat) :=
  bestBy? (fun a b => decide (a.2 ≤ b.2)) (candidates.filterMap (g.candidate start target cost))

/-- The selected route reaches a target at the reported cost. No qualifying
candidate costs less. -/
theorem cheapestRoute?_spec {start : S} {target : S → Bool} {candidates : List (List S)}
    {cost : S → S → Nat} {steps : List S} {amount : Nat}
    (found : g.cheapestRoute? start target candidates cost = some (steps,amount)) :
    steps ∈ candidates ∧ g.routeCost? start steps cost = some amount ∧
      (∃ finish, g.follow start steps = some finish ∧ target finish) ∧
      ∀ other ∈ candidates, ∀ v n, g.follow start other = some v → target v →
        g.routeCost? start other cost = some n → amount ≤ n := by
  unfold cheapestRoute? at found
  obtain ⟨mem,best⟩ := bestBy?_spec
    (by intros; simp_all only [decide_eq_true_eq]; omega)
    (by intros; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) found
  obtain ⟨path,hp,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨rfl,value,valid⟩ := (g.candidate_eq ..).mp h
  refine ⟨hp,value,valid,?_⟩
  intro other ho v n hv goal paid
  exact of_decide_eq_true (best (other,n) (List.mem_filterMap.mpr
    ⟨other,ho,(g.candidate_eq ..).mpr ⟨rfl,paid,v,hv,goal⟩⟩))

/-- Failure excludes every listed route that reaches a target. -/
theorem cheapestRoute?_eq_none_iff (start : S) (target : S → Bool)
    (candidates : List (List S)) (cost : S → S → Nat) :
    g.cheapestRoute? start target candidates cost = none ↔
      ∀ path ∈ candidates, ∀ v, g.follow start path = some v → target v = false := by
  unfold cheapestRoute?
  rw [bestBy?_eq_head?_mergeSort
    (by intros; simp_all only [decide_eq_true_eq]; omega)
    (by intros; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)]
  rw [List.head?_eq_none_iff, ← List.length_eq_zero_iff, List.length_mergeSort,
    List.length_eq_zero_iff,List.filterMap_eq_nil_iff]
  apply forall_congr'
  intro path
  apply forall_congr'
  intro _
  cases e : g.follow start path with
  | none => simp [candidate,priced_eq,e]
  | some v => cases h : target v <;> simp [candidate,priced_eq,e,h]

end Gamelib.Network
