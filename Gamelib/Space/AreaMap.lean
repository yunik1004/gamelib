import Gamelib.Verification.Recovery.Analysis

/-! Connect places with doors, items and events. Search for a complete route
and for a sequence of moves that leaves the player stuck. -/

namespace Gamelib

/-- A directed link. It opens when the player holds all facts in `needs` and
no fact in `without`. Crossing it adds the facts in `sets`, such as a collapse. -/
structure AreaMap.Door (P F : Type) where
  src : P
  dst : P
  needs : List F := []
  without : List F := []
  sets : List F := []
  deriving Repr, DecidableEq

/-- An optional item, switch or event at a place. The player can take it once. -/
structure AreaMap.Find (P F : Type) where
  place : P
  grants : F
  needs : List F := []
  without : List F := []
  deriving Repr, DecidableEq

/-- A map at the scale of places. A place can be a room, a course or a region.
Facts are permanent. Use `without` for a path that a fact closes. -/
structure AreaMap (P F : Type) where
  places : List P
  doors : List (AreaMap.Door P F)
  finds : List (AreaMap.Find P F) := []
  deriving Repr

namespace AreaMap
variable {P F : Type}

inductive Act (P F : Type) where
  | go (dst : P)
  | take (fact : F)
  deriving Repr, DecidableEq

/-- Facts stay in declaration order, so the order of pickups does not matter. -/
structure Spot (P F : Type) where
  place : P
  held : List F
  deriving Repr, DecidableEq, Hashable

/-- A two-way link with the same conditions in both directions. -/
def both (a b : P) (needs : List F := []) (without : List F := []) : List (Door P F) :=
  [⟨a,b,needs,without,[]⟩,⟨b,a,needs,without,[]⟩]

variable [DecidableEq F] (m : AreaMap P F)

/-- Every fact that a find or a door can add, without repeats. -/
def facts : List F := (m.finds.map (·.grants) ++ m.doors.flatMap (·.sets)).eraseDups

def Allowed (needs without held : List F) : Prop :=
  (∀ f ∈ needs, f ∈ held) ∧ ∀ f ∈ without, f ∉ held

instance (needs without held : List F) : Decidable (Allowed needs without held) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Add facts and restore declaration order. Keep facts from outside this map first. -/
def gain (held new : List F) : List F :=
  held.filter (· ∉ m.facts) ++ m.facts.filter fun f => f ∈ held ∨ f ∈ new

variable [DecidableEq P]

/-- Try doors in order. The first open door to the destination applies. -/
def step (s : Spot P F) : Act P F → Option (Spot P F)
  | .go dst => (m.doors.find? fun d =>
      d.src = s.place ∧ d.dst = dst ∧ Allowed d.needs d.without s.held).map
        fun d => ⟨dst,m.gain s.held d.sets⟩
  | .take f => if f ∉ s.held ∧ ∃ x ∈ m.finds, x.place = s.place ∧ x.grants = f ∧
      Allowed x.needs x.without s.held then some ⟨s.place,m.gain s.held [f]⟩ else none

def actions : List (Act P F) :=
  (m.doors.map (·.dst)).eraseDups.map .go ++ (m.finds.map (·.grants)).eraseDups.map .take

def system (start : P) (held : List F := []) : System (Spot P F) (Act P F) Empty where
  initial := ⟨start,m.gain held []⟩
  step s a := (m.step s a).map fun t => ⟨t,[]⟩

/-- An action outside the list never succeeds, so the search covers every move. -/
theorem step_mem_actions {s t : Spot P F} {a : Act P F} (h : m.step s a = some t) :
    a ∈ m.actions := by
  cases a with
  | go dst =>
    simp only [step,Option.map_eq_some_iff] at h
    obtain ⟨d,found,_⟩ := h
    have ok := List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    simp only [decide_eq_true_eq] at ok
    simp only [actions,List.mem_append,List.mem_map,List.mem_eraseDups]
    exact .inl ⟨dst,⟨d,mem,ok.2.1⟩,rfl⟩
  | take f =>
    simp only [step] at h
    split at h
    · rename_i ok
      obtain ⟨_,x,mem,_,eq,_⟩ := ok
      simp only [actions,List.mem_append,List.mem_map,List.mem_eraseDups]
      exact .inr ⟨f,⟨x,mem,eq⟩,rfl⟩
    · cases h

/-- No move removes a fact. -/
theorem step_keeps {s t : Spot P F} {a : Act P F} (h : m.step s a = some t)
    {f : F} (held : f ∈ s.held) : f ∈ t.held := by
  have keep (new : List F) : f ∈ m.gain s.held new := by
    by_cases known : f ∈ m.facts <;> simp [gain,held,known]
  cases a with
  | go dst =>
    simp only [step,Option.map_eq_some_iff] at h
    obtain ⟨d,_,rfl⟩ := h
    exact keep _
  | take g =>
    simp only [step] at h
    split at h
    · cases h; exact keep _
    · cases h

section Search
variable [Hashable P] [Hashable F]

/-- A shortest list of moves and pickups that reaches the goal. -/
def walkthrough (start : P) (goal : Spot P F → Bool) (limit : Nat) (held : List F := []) :
    RouteResult (Act P F) :=
  (m.system start held).findRoute m.actions limit goal

/-- `unreachable` covers every sequence of moves, not only those within the limit. -/
theorem walkthrough_unreachable {start : P} {goal : Spot P F → Bool} {limit : Nat}
    {held : List F} (h : m.walkthrough start goal limit held = .unreachable)
    {s : Spot P F} (reached : (m.system start held).Reachable s) : goal s = false := by
  apply System.findRoute_unreachable _ h _ reached
  intro s _ a c ok
  simp only [system,Option.map_eq_some_iff] at ok
  obtain ⟨t,ok,_⟩ := ok
  exact m.step_mem_actions ok

/-- Check that the goal stays reachable after every sequence of moves.
`trapped` gives moves that lead to a position with no way to the goal. -/
def softlock (start : P) (goal : Spot P F → Bool) (limit : Nat) (held : List F := []) :=
  (m.system start held).recovery m.actions limit goal

end Search

/-- A mistake in the declaration of a map. -/
inductive Issue (P F : Type) where
  | repeated (place : P)
  | unknown (place : P)
  /-- A condition uses a fact that nothing grants. -/
  | ungranted (fact : F)
  deriving Repr, DecidableEq

/-- List repeated places, then unknown places, then conditions that nothing can meet.
List the facts that the player can hold at the start in `carried`. -/
def issues (carried : List F := []) : List (Issue P F) :=
  let used := m.doors.flatMap (fun d => [d.src,d.dst]) ++ m.finds.map (·.place)
  let asked := m.doors.flatMap (fun d => d.needs ++ d.without) ++
    m.finds.flatMap fun x => x.needs ++ x.without
  (m.places.eraseDups.filter fun p => 1 < m.places.count p).map .repeated ++
    (used.eraseDups.filter (· ∉ m.places)).map .unknown ++
    (asked.eraseDups.filter fun f => f ∉ m.facts ∧ f ∉ carried).map .ungranted

end AreaMap
end Gamelib
