import Gamelib.Verification.Recovery.Analysis

/-! What the answers of `System.recovery` say about the states that a run can reach from a given state. -/

namespace Gamelib

namespace System
variable {S A E : Type} (m : System S A E)

/-- The states that a run from `s` can reach. -/
def ReachableFrom (s t : S) : Prop := ({m with initial := s} : System S A E).Reachable t

variable {m}

theorem ReachableFrom.step {s t u : S} {a : A} {events : List E} (h : m.ReachableFrom s t)
    (one : m.step t a = some ⟨u,events⟩) : m.ReachableFrom s u :=
  Reachable.next (m := {m with initial := s}) h one

theorem ReachableFrom.of_run {s : S} {path : List A} {out : Change S E} (run : m.runFrom s path = some out) :
    m.ReachableFrom s out.state := by
  apply (reachable_iff_replay _ _).mpr
  refine ⟨path,out.signals,?_⟩
  suffices ∀ (path : List A) (r : S), ({m with initial := s} : System S A E).runFrom r path = m.runFrom r path by
    rw [replay,this]; exact run
  intro path
  induction path with
  | nil => intro r; rfl
  | cons a rest ih => intro r; simp only [runFrom,ih]

theorem ReachableFrom.run {s t : S} (h : m.ReachableFrom s t) :
    ∃ path events, m.runFrom s path = some ⟨t,events⟩ := by
  obtain ⟨path,events,run⟩ := (reachable_iff_replay _ _).mp h
  refine ⟨path,events,?_⟩
  suffices ∀ (path : List A) (r : S), ({m with initial := s} : System S A E).runFrom r path = m.runFrom r path by
    rw [← this]; exact run
  intro path
  induction path with
  | nil => intro r; rfl
  | cons a rest ih => intro r; simp only [runFrom,ih]

theorem ReachableFrom.reachable {s t : S} (seen : m.Reachable s) (h : m.ReachableFrom s t) : m.Reachable t := by
  induction h with
  | start => exact seen
  | next _ step ih => exact .next ih step

section Recovery
variable [BEq S] [Hashable S] [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat} {goal : S → Bool}

omit [BEq S] [Hashable S] [LawfulBEq S] [DecidableEq A] in
private theorem keys_of_run (covers : ∀ s a c, m.step s a = some c → a ∈ actions) {s : S} {path : List A}
    {out : Change S E} (run : m.runFrom s path = some out) : ∀ a ∈ path, a ∈ actions := by
  induction path generalizing s out with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨first,last,step,tail,_⟩ := m.runFrom_cons_iff.mp run
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact covers _ _ _ step
    · exact ih tail b mem

/-- After a safe answer, each reachable state has a way to the goal. -/
theorem recovery_safe (covers : ∀ s a c, m.step s a = some c → a ∈ actions) {dist : Std.HashMap S Nat}
    (h : m.recovery actions limit goal = .safe dist) {s : S} (seen : m.Reachable s) :
    ∃ t, m.ReachableFrom s t ∧ goal t = true := by
  have ok := m.recovery_sound actions limit goal
  rw [h] at ok
  obtain ⟨path,events,run⟩ := (reachable_iff_replay _ _).mp seen
  obtain ⟨n,hit⟩ := m.recovery_replay ok (keys_of_run covers run) run
  obtain ⟨rest,_,_,out,tail,yes⟩ := m.recovery_witness ok hit
  exact ⟨_,.of_run tail,yes⟩

/-- After the answer `trapped`, some reachable state has no way to the goal. -/
theorem recovery_trapped (covers : ∀ s a c, m.step s a = some c → a ∈ actions) {path : List A}
    (h : m.recovery actions limit goal = .trapped path) :
    ∃ s, m.Reachable s ∧ ∀ t, m.ReachableFrom s t → goal t = false := by
  have ok := m.recovery_sound actions limit goal
  rw [h] at ok
  obtain ⟨_,_,out,run,none⟩ := ok
  refine ⟨out.state,(reachable_iff_replay _ _).mpr ⟨path,out.signals,run⟩,fun t from_ => ?_⟩
  obtain ⟨rest,events,tail⟩ := from_.run
  exact none rest (keys_of_run covers tail) _ tail

end Recovery
end System
end Gamelib
