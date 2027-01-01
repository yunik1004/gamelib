import Gamelib.Space.Network

namespace Gamelib
/-- A finite inductive invariant with a decreasing escape edge for each non-goal. -/
structure Progress (S : Type) where
  states : List S
  next : S → List S
  goal : S → Bool
  rank : S → Nat

namespace Progress
variable {S : Type} [DecidableEq S] (m : Progress S)

/-- The states that have a move out of the list, or that are no goal and have no move to a lower rank. -/
def issues := m.states.filter fun s =>
  let successors := m.next s
  let rank := m.rank s
  !successors.all m.states.contains ||
  !(m.goal s || successors.any (fun t => m.rank t < rank))

def valid : Prop := ∀ s ∈ m.states, (∀ t ∈ m.next s, t ∈ m.states) ∧
  (m.goal s = true ∨ ∃ t ∈ m.next s, m.rank t < m.rank s)

theorem issues_iff : m.issues = [] ↔ m.valid := by
  have branch (b : Bool) (p : Prop) : (b = false → p) ↔ b = true ∨ p := by cases b <;> simp
  simp [issues, List.filter_eq_nil_iff, valid, branch]

theorem checked (ok : m.issues = []) : m.valid := m.issues_iff.mp ok

def SoftlockFree (start : S) : Prop := ∀ s, PathTo m.next start s →
  ∃ t, PathTo m.next s t ∧ m.goal t = true

omit [DecidableEq S] in
theorem escape (v : m.valid) (s : S) (hs : s ∈ m.states) :
    ∃ t, PathTo m.next s t ∧ m.goal t = true := by
  rcases (v s hs).2 with h | ⟨t, ht, lt⟩
  · exact ⟨s, .here _, h⟩
  · obtain ⟨u, path, done⟩ := escape v t ((v s hs).1 t ht)
    exact ⟨u, .step ht path, done⟩
termination_by m.rank s

omit [DecidableEq S] in
theorem safe (v : m.valid) {start : S} (h : start ∈ m.states) : m.SoftlockFree start := by
  intro s p
  exact m.escape v s (p.stays (· ∈ m.states) h fun x hx => (v x hx).1)

end Progress

/-- Grow backwards from the goal set. The index of the first layer is an escape rank. -/
def layersTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (known : List S) : Nat → List (List S)
  | 0 => [known]
  | n+1 =>
    let added := states.filter fun s => !known.contains s && (next s).any known.contains
    if added.isEmpty then [known] else known :: layersTo states next (added ++ known) n

private theorem layersTo_ne_nil {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (known : List S) (fuel : Nat) :
    layersTo states next known fuel ≠ [] := by
  cases fuel with
  | zero => simp [layersTo]
  | succ n => rw [layersTo]; split <;> simp

private theorem layersTo_spec {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (closed : ∀ a ∈ states, ∀ b ∈ next a, b ∈ states)
    (goals known : List S) (fuel : Nat)
    (bound : (states.filter (!known.contains ·)).length ≤ fuel)
    (base : goals ⊆ known)
    (sound : ∀ x ∈ known, ∃ t ∈ goals, PathTo next x t)
    (s : S) (hs : s ∈ states) :
    s ∈ (layersTo states next known fuel).getLast?.getD [] ↔
      ∃ t ∈ goals, PathTo next s t := by
  induction fuel generalizing known
  all_goals
    let added := states.filter fun x => !known.contains x && (next x).any known.contains
    have mem (x : S) : x ∈ added ↔ x ∈ states ∧ x ∉ known ∧ ∃ y ∈ next x, y ∈ known := by
      simp [added]
    have fixed (stop : added = []) :
        s ∈ known ↔ ∃ t ∈ goals, PathTo next s t := by
      refine ⟨sound s, ?_⟩
      rintro ⟨t, goal, path⟩
      by_cases h : s ∈ known
      · exact h
      have avoid := path.stays (fun x => x ∈ states ∧ x ∉ known) ⟨hs,h⟩ (by
        intro x hx y hy
        refine ⟨closed x hx.1 y hy, fun hit => ?_⟩
        have bad := (mem x).mpr ⟨hx.1,hx.2,y,hy,hit⟩
        rw [stop] at bad
        contradiction)
      exact absurd (base goal) avoid.2
    have dec (h : added ≠ []) :
        (states.filter (!(added ++ known).contains ·)).length <
          (states.filter (!known.contains ·)).length := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨h1,h2,_⟩ := (mem x).mp hx
      exact Network.remaining_lt states known added h1 h2 hx
    rw [layersTo]
  case zero =>
    apply fixed
    by_cases h : added = []
    · exact h
    · have := dec h
      omega
  case succ n ih =>
    change s ∈ (if added.isEmpty then [known] else
      known :: layersTo states next (added ++ known) n).getLast?.getD [] ↔ _
    split
    · rename_i stop
      exact fixed (List.isEmpty_iff.mp stop)
    · rename_i grow
      have lt := dec (fun h => grow (List.isEmpty_iff.mpr h))
      rw [List.getLast?_cons_of_ne_nil (layersTo_ne_nil _ _ _ _)]
      apply ih _ (by omega) (fun _ h => List.mem_append_right _ (base h))
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y,hy,hit⟩ := ((mem x).mp h).2.2
        obtain ⟨t,ht,path⟩ := sound y hit
        exact ⟨t,ht,.step hy path⟩
      · exact sound x h

/-- The last backward layer contains every listed state with a finite path to a goal. -/
theorem mem_last_layersTo {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (closed : ∀ a ∈ states, ∀ b ∈ next a, b ∈ states)
    (goals : List S) (s : S) (hs : s ∈ states) :
    s ∈ (layersTo states next goals states.length).getLast?.getD [] ↔
      ∃ t ∈ goals, PathTo next s t :=
  layersTo_spec states next closed goals goals states.length (List.length_filter_le _ _)
    (fun _ h => h) (fun x h => ⟨x,h,.here x⟩) s hs

/-- A certificate with the number of steps to the nearest goal as the rank. Its `issues` are the states without a way to a goal. -/
def progressTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (goal : S → Bool) : Progress S :=
  let ls := layersTo states next (states.filter goal) states.length
  ⟨states,next,goal,fun s => ls.findIdx (·.contains s)⟩

end Gamelib
