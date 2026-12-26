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
  deriving Repr, DecidableEq, Inhabited

/-- An optional item, switch or event at a place. The player can take it once. -/
structure AreaMap.Find (P F : Type) where
  place : P
  grants : F
  needs : List F := []
  without : List F := []
  deriving Repr, DecidableEq, Inhabited

/-- A map at the scale of places. A place can be a room, a course or a region.
Facts are permanent. Use `without` for a path that a fact closes. -/
structure AreaMap (P F : Type) where
  places : List P
  doors : List (AreaMap.Door P F)
  finds : List (AreaMap.Find P F) := []
  deriving Repr, Inhabited

namespace AreaMap
variable {P F : Type}

/-- All choices of `n` entries in the order of the list. -/
def combos {A : Type} : Nat → List A → List (List A)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: l => (combos n l).map (a :: ·) ++ combos (n+1) l

/-- Some choice of `n` entries has a property exactly when at least `n` entries have it. -/
theorem combos_iff {A : Type} (p : A → Bool) (n : Nat) (l : List A) :
    (∃ c ∈ combos n l, ∀ a ∈ c, p a = true) ↔ n ≤ l.countP p := by
  induction l generalizing n with
  | nil => cases n <;> simp [combos]
  | cons a l ih =>
    cases n with
    | zero => simp [combos]
    | succ n =>
      have one := ih n
      have two := ih (n+1)
      simp only [combos,List.mem_append,List.mem_map,or_and_right,exists_or,List.countP_cons]
      rw [two,show (∃ c, (∃ b ∈ combos n l, a :: b = c) ∧ ∀ x ∈ c, p x = true) ↔ p a = true ∧ ∃ b ∈ combos n l, ∀ x ∈ b, p x = true from
        ⟨fun ⟨_,⟨b,mem,e⟩,all⟩ => by subst e; exact ⟨all a List.mem_cons_self,b,mem,fun x hx => all x (List.mem_cons_of_mem _ hx)⟩,
          fun ⟨pa,b,mem,all⟩ => ⟨_,⟨b,mem,rfl⟩,fun x hx => (List.mem_cons.mp hx).elim (· ▸ pa) (all x)⟩⟩,one]
      cases p a <;> simp <;> omega

/-- The same find with one more condition: the player holds at least `n` of these facts. -/
def Find.needsOf (x : Find P F) (n : Nat) (among : List F) : List (Find P F) :=
  (combos n among).map fun c => {x with needs := x.needs ++ c}

/-- The same find with one more condition: the player lacks at least `n` of these facts. -/
def Find.lacksOf (x : Find P F) (n : Nat) (among : List F) : List (Find P F) :=
  (combos n among).map fun c => {x with without := x.without ++ c}

/-- A find without a place of its own, such as a conclusion. The player can take it in each of these places.
The field `place` of `x` has no meaning here. -/
def Find.anywhere (x : Find P F) (places : List P) : List (Find P F) := places.map fun p => {x with place := p}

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
  deriving Repr, DecidableEq, Hashable, Inhabited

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

/-- End the game after each fact in `over`: no find and no door gives a new fact then. Doors that give no
fact stay as they are, because a walk after the end changes nothing. -/
def ending (over : List F) : AreaMap P F where
  places := m.places
  doors := m.doors.map fun d => if d.sets = [] then d else {d with without := d.without ++ over}
  finds := m.finds.map fun x => {x with without := x.without ++ over}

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

/-! A search asks for the next position many times. So it first sorts the doors and the finds by
place and lists the facts once. The compiled code of `system` uses this table. The theorem
`system_fast` proves that both give the same system. -/

/-- The doors and the finds of a map in groups for each place, and all facts. -/
structure Internal.Table (P F : Type) where
  facts : List F
  doors : List (P × List (Door P F))
  finds : List (P × List (Find P F))

omit [DecidableEq F] in
private theorem lookup_groups {A : Type} (key : A → P) (l : List A) (q : P) :
    ((((l.map key).eraseDups.map fun p => (p,l.filter fun x => key x = p)).lookup q).getD []) =
      l.filter fun x => key x = q := by
  have all : ∀ ks : List P, (ks.map fun p => (p,l.filter fun x => key x = p)).lookup q =
      if q ∈ ks then some (l.filter fun x => key x = q) else none := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      by_cases h : q = k
      · subst h; simp
      · have : (q == k) = false := by simpa using h
        simp [List.lookup_cons,this,ih,h]
  rw [all]
  split
  · rfl
  · rename_i no
    symm
    simp only [List.mem_eraseDups,List.mem_map,not_exists,not_and] at no
    simpa [List.filter_eq_nil_iff] using no

@[noinline] def Internal.table : Table P F where
  facts := m.facts
  doors := (m.doors.map (·.src)).eraseDups.map fun p => (p,m.doors.filter fun d => d.src = p)
  finds := (m.finds.map (·.place)).eraseDups.map fun p => (p,m.finds.filter fun x => x.place = p)

private def allowed (needs without held : List F) : Bool :=
  needs.all held.contains && !without.any held.contains

omit [DecidableEq P] in
private theorem allowed_eq (needs without held : List F) :
    allowed needs without held = decide (Allowed needs without held) := by
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  simp [allowed,Allowed]

private def Internal.Table.gain (t : Table P F) (held new : List F) : List F :=
  held.filter (!t.facts.contains ·) ++ t.facts.filter fun f => held.contains f || new.contains f

omit [DecidableEq P] in
private theorem Internal.Table.gain_eq {t : Table P F} (same : t.facts = m.facts) (held new : List F) :
    t.gain held new = m.gain held new := by
  simp [gain,AreaMap.gain,same]

/-- The step of a map with the sorted table of this map. -/
def Internal.Table.step (t : Table P F) (s : Spot P F) : Act P F → Option (Spot P F)
  | .go dst => (((t.doors.lookup s.place).getD []).find? fun d =>
      d.dst = dst && allowed d.needs d.without s.held).map fun d => ⟨dst,t.gain s.held d.sets⟩
  | .take f => if !s.held.contains f && ((t.finds.lookup s.place).getD []).any fun x =>
      x.grants = f && allowed x.needs x.without s.held then some ⟨s.place,t.gain s.held [f]⟩ else none
  | .via i => (m.doors[i]?).bind fun d => if m.shadowed i && d.src = s.place && allowed d.needs d.without s.held then
      some ⟨d.dst,t.gain s.held d.sets⟩ else none

theorem Internal.table_step (s : Spot P F) (a : Act P F) : (Internal.table m).step m s a = m.step s a := by
  have facts : (Internal.table m).facts = m.facts := rfl
  have doors := lookup_groups (·.src) m.doors s.place
  have finds := lookup_groups (·.place) m.finds s.place
  cases a with
  | go dst =>
    simp only [Table.step,AreaMap.step,Table.gain_eq m facts,allowed_eq]
    rw [show ((Internal.table m).doors.lookup s.place).getD [] = _ from doors,List.find?_filter]
    simp [Bool.decide_and]
  | take f =>
    simp only [Table.step,AreaMap.step,Table.gain_eq m facts,allowed_eq]
    rw [show ((Internal.table m).finds.lookup s.place).getD [] = _ from finds,List.any_filter]
    simp
  | via i => simp [Table.step,AreaMap.step,Table.gain_eq m facts,allowed_eq,and_assoc]

private def systemFast (start : P) (held : List F := []) : System (Spot P F) (Act P F) Empty :=
  let t := Internal.table m
  { initial := ⟨start,t.gain held []⟩, step := fun s a => (t.step m s a).map fun u => ⟨u,[]⟩ }

@[csimp] theorem system_fast : @system = @systemFast := by
  funext P F _ m _ start held
  simp only [system,systemFast,Internal.table_step,Internal.Table.gain_eq m (rfl : (Internal.table m).facts = m.facts)]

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

/-- After an ending no move gives a fact. -/
theorem ending_step {over : List F} {s t : Spot P F} {a : Act P F} (h : (m.ending over).step s a = some t)
    {f : F} (last : f ∈ over) (held : f ∈ s.held) {g : F} (new : g ∈ t.held) : g ∈ s.held := by
  have door {d : Door P F} (mem : d ∈ (m.ending over).doors) (ok : Allowed d.needs d.without s.held)
      (g' : g ∈ (m.ending over).gain s.held d.sets) : g ∈ s.held := by
    simp only [ending,List.mem_map] at mem
    obtain ⟨e,_,rfl⟩ := mem
    split at g'
    · rename_i none
      rw [none] at g'
      simp only [gain,List.mem_append,List.mem_filter,decide_eq_true_eq] at g'
      rcases g' with g' | g'
      · exact g'.1
      · exact g'.2.elim id (by simp)
    · rename_i some
      simp only [some,ite_false] at ok
      exact absurd held (ok.2 f (List.mem_append_right _ last))
  cases a with
  | go dst =>
    simp only [step,Option.map_eq_some_iff] at h
    obtain ⟨d,found,rfl⟩ := h
    have ok := List.find?_some found
    simp only [decide_eq_true_eq] at ok
    exact door (List.mem_of_find?_eq_some found) ok.2.2 new
  | take k =>
    simp only [step] at h
    split at h
    · rename_i ok
      obtain ⟨_,x,mem,_,_,able⟩ := ok
      simp only [ending,List.mem_map] at mem
      obtain ⟨y,_,rfl⟩ := mem
      exact absurd held (able.2 f (List.mem_append_right _ last))
    · cases h
  | via i =>
    simp only [step,Option.bind_eq_some_iff] at h
    obtain ⟨d,hit,h⟩ := h
    split at h
    · rename_i ok
      cases h
      exact door (List.mem_of_getElem? hit) ok.2.2 new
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
