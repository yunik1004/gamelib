import Gamelib.Core.Grouping.Distinct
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
  /-- Use the first open door to this place. -/
  | go (dst : P)
  | take (fact : F)
  /-- Use the door with this number in `doors`. The search needs it for a door that adds other
  facts than an earlier door with the same ends. -/
  | via (door : Nat)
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

/-- An earlier door has the same ends and adds other facts, so `go` can miss this door. -/
def shadowed (i : Nat) : Bool := (m.doors[i]?).any fun d =>
  (m.doors.take i).any fun e => e.src = d.src ∧ e.dst = d.dst ∧ e.sets ≠ d.sets

/-- `go` tries the doors in order. The first open door to the destination applies.
`via` works only for a shadowed door. -/
def step (s : Spot P F) : Act P F → Option (Spot P F)
  | .go dst => (m.doors.find? fun d =>
      d.src = s.place ∧ d.dst = dst ∧ Allowed d.needs d.without s.held).map
        fun d => ⟨dst,m.gain s.held d.sets⟩
  | .take f => if f ∉ s.held ∧ ∃ x ∈ m.finds, x.place = s.place ∧ x.grants = f ∧
      Allowed x.needs x.without s.held then some ⟨s.place,m.gain s.held [f]⟩ else none
  | .via i => (m.doors[i]?).bind fun d => if m.shadowed i ∧ d.src = s.place ∧ Allowed d.needs d.without s.held then
      some ⟨d.dst,m.gain s.held d.sets⟩ else none

/-- Every choice of the player. `via` appears only for shadowed doors. -/
def actions : List (Act P F) :=
  (m.doors.map (·.dst)).eraseDups.map .go ++ (m.finds.map (·.grants)).eraseDups.map .take ++
    ((List.range m.doors.length).filter m.shadowed).map .via

def system (start : P) (held : List F := []) : System (Spot P F) (Act P F) Empty where
  initial := ⟨start,m.gain held []⟩
  step s a := (m.step s a).map fun t => ⟨t,[]⟩

/-- The list of actions covers the result of every open door. -/
theorem door_covered {s : Spot P F} {i : Nat} {d : Door P F} (hit : m.doors[i]? = some d)
    (src : d.src = s.place) (allowed : Allowed d.needs d.without s.held) :
    ∃ a ∈ m.actions, m.step s a = some ⟨d.dst,m.gain s.held d.sets⟩ := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  by_cases hidden : m.shadowed i = true
  · refine ⟨.via i,?_,by simp [step,hit,src,allowed,hidden]⟩
    simp only [actions,List.mem_append,List.mem_map,List.mem_filter,List.mem_range]
    exact .inr ⟨i,⟨lt,hidden⟩,rfl⟩
  · refine ⟨.go d.dst,?_,?_⟩
    · simp only [actions,List.mem_append,List.mem_map,List.mem_eraseDups]
      exact .inl (.inl ⟨d.dst,⟨d,eq ▸ List.getElem_mem lt,rfl⟩,rfl⟩)
    · let open_ : Door P F → Bool := fun e =>
        decide (e.src = s.place ∧ e.dst = d.dst ∧ Allowed e.needs e.without s.held)
      have good : open_ d = true := by simp [open_,src,allowed]
      have split : m.doors = m.doors.take i ++ d :: m.doors.drop (i+1) := by
        rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
      have found : ∃ e, m.doors.find? open_ = some e ∧ e.sets = d.sets := by
        cases early : (m.doors.take i).find? open_ with
        | none => exact ⟨d,by rw [split,List.find?_append,early]; simp [good],rfl⟩
        | some e =>
          refine ⟨e,by rw [split,List.find?_append,early]; rfl,?_⟩
          have ok := List.find?_some early
          have mem := List.mem_of_find?_eq_some early
          simp only [open_,decide_eq_true_eq] at ok
          apply Decidable.byContradiction
          intro other
          apply hidden
          simp only [shadowed,hit,Option.any_some,List.any_eq_true,decide_eq_true_eq]
          exact ⟨e,mem,ok.1.trans src.symm,ok.2.1,other⟩
      obtain ⟨e,found,same⟩ := found
      simp only [step]
      rw [show (m.doors.find? fun e => decide (e.src = s.place ∧ e.dst = d.dst ∧
        Allowed e.needs e.without s.held)) = some e from found]
      simp [same]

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
    exact .inl (.inl ⟨dst,⟨d,mem,ok.2.1⟩,rfl⟩)
  | take f =>
    simp only [step] at h
    split at h
    · rename_i ok
      obtain ⟨_,x,mem,_,eq,_⟩ := ok
      simp only [actions,List.mem_append,List.mem_map,List.mem_eraseDups]
      exact .inl (.inr ⟨f,⟨x,mem,eq⟩,rfl⟩)
    · cases h
  | via i =>
    simp only [step,Option.bind_eq_some_iff] at h
    obtain ⟨d,hit,h⟩ := h
    split at h
    · rename_i ok
      simp only [actions,List.mem_append,List.mem_map,List.mem_filter,List.mem_range]
      exact .inr ⟨i,⟨(List.getElem?_eq_some_iff.mp hit).1,ok.1⟩,rfl⟩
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
  | via i =>
    simp only [step,Option.bind_eq_some_iff] at h
    obtain ⟨d,_,h⟩ := h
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
  (repeatedValues m.places).map .repeated ++
    (used.eraseDups.filter (· ∉ m.places)).map .unknown ++
    (asked.eraseDups.filter fun f => f ∉ m.facts ∧ f ∉ carried).map .ungranted

end AreaMap
end Gamelib
