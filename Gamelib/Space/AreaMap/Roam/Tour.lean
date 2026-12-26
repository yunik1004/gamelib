import Gamelib.Space.AreaMap

/-! The search of `AreaMap.Roam`. It takes all free facts at once and branches only at real choices. `AreaMap.Roam` proves its answers. -/

namespace Gamelib

namespace AreaMap
variable {P F : Type}

/-- What the player wants: one of these places, and all facts of one of these lists. An empty list of
places means each place. More facts never make a goal false. -/
structure Goal (P F : Type) where
  facts : List (List F)
  places : List P := []
  deriving Repr

variable [DecidableEq P] [DecidableEq F] (m : AreaMap P F)

def Goal.met (g : Goal P F) (s : Spot P F) : Bool :=
  (g.places.isEmpty || g.places.contains s.place) && g.facts.any fun l => l.all s.held.contains

omit m in
theorem Goal.met_iff (g : Goal P F) (s : Spot P F) :
    g.met s = true ↔ (g.places = [] ∨ s.place ∈ g.places) ∧ ∃ l ∈ g.facts, ∀ f ∈ l, f ∈ s.held := by
  simp [met]

/-- Facts that no find allows, for example the endings of a game. -/
def final : List F :=
  (m.finds.flatMap (·.without)).eraseDups.filter fun f => m.finds.all (·.without.contains f)

/-- Facts whose order matters: some find forbids the fact, or the player can lose the chance to get it. -/
def choices : List F :=
  let final := m.final
  (m.finds.flatMap fun x => x.without ++ if x.without.all final.contains then [] else [x.grants]).eraseDups

/-- The player can walk back through each door, no door ever shuts for good, and no door makes a choice.
The functions of this module answer only for such maps. -/
def roams : Bool :=
  let hard := m.choices
  m.doors.all fun d => d.without.isEmpty && d.sets.all (!hard.contains ·) &&
    m.doors.any fun e => e.src = d.dst && e.dst = d.src && (e.needs ++ e.sets).all (d.needs ++ d.sets).contains

/-- The rooms that are open now and the facts. -/
structure Tour (P F : Type) where
  rooms : List P
  held : List F
  deriving Repr, DecidableEq, Hashable

namespace Tour

/-- Add an exit in the order of the doors, so equal sets of rooms give equal lists. -/
def enter (rooms : List P) (dst : P) : List P :=
  let all := (m.doors.map (·.dst)).eraseDups
  rooms.filter (!all.contains ·) ++ all.filter fun p => rooms.contains p || p = dst

/-- Open one more room or take one more free fact. -/
def next? (hard : List F) (t : Tour P F) : Option (Tour P F) :=
  match m.doors.find? fun d => t.rooms.contains d.src && d.needs.all t.held.contains &&
      !(t.rooms.contains d.dst && d.sets.all t.held.contains) with
  | some d => some ⟨enter m t.rooms d.dst,m.gain t.held d.sets⟩
  | none => (m.finds.find? fun x => t.rooms.contains x.place && !t.held.contains x.grants &&
      !hard.contains x.grants && decide (Allowed x.needs x.without t.held)).map
        fun x => ⟨t.rooms,m.gain t.held [x.grants]⟩

variable {m}

omit [DecidableEq F] in
theorem mem_enter {rooms : List P} {d : Door P F} (hit : d ∈ m.doors) {p : P} :
    p ∈ enter m rooms d.dst ↔ p ∈ rooms ∨ p = d.dst := by
  have known : d.dst ∈ (m.doors.map (·.dst)).eraseDups := by
    simp only [List.mem_eraseDups,List.mem_map]; exact ⟨d,hit,rfl⟩
  simp only [enter,List.mem_append,List.mem_filter,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact .inl h
    · exact h
  · rintro (h | rfl)
    · by_cases k : p ∈ (m.doors.map (·.dst)).eraseDups
      · exact .inr ⟨k,.inl h⟩
      · exact .inl ⟨h,k⟩
    · exact .inr ⟨known,.inr rfl⟩

omit [DecidableEq P] in
theorem mem_gain {held new : List F} (known : ∀ f ∈ new, f ∈ m.facts) {f : F} :
    f ∈ m.gain held new ↔ f ∈ held ∨ f ∈ new := by
  by_cases k : f ∈ m.facts
  · simp [AreaMap.gain,k]
  · have : f ∉ new := fun h => k (known f h)
    simp [AreaMap.gain,k,this]

omit [DecidableEq P] in
theorem sets_known {d : Door P F} (hit : d ∈ m.doors) : ∀ f ∈ d.sets, f ∈ m.facts := by
  intro f h
  simp only [AreaMap.facts,List.mem_eraseDups,List.mem_append,List.mem_flatMap]
  exact .inr ⟨d,hit,h⟩

omit [DecidableEq P] in
theorem grant_known {x : Find P F} (hit : x ∈ m.finds) : ∀ f ∈ [x.grants], f ∈ m.facts := by
  intro f h
  rw [List.mem_singleton] at h
  simp only [AreaMap.facts,List.mem_eraseDups,List.mem_append,List.mem_map]
  exact .inl ⟨x,hit,h.symm⟩

/-- What one step does. -/
theorem next_cases {hard : List F} {t u : Tour P F} (h : t.next? m hard = some u) :
    (∃ d ∈ m.doors, d.src ∈ t.rooms ∧ (∀ f ∈ d.needs, f ∈ t.held) ∧ (d.dst ∉ t.rooms ∨ ∃ f ∈ d.sets, f ∉ t.held) ∧
      (∀ p, p ∈ u.rooms ↔ p ∈ t.rooms ∨ p = d.dst) ∧ ∀ f, f ∈ u.held ↔ f ∈ t.held ∨ f ∈ d.sets) ∨
    (∃ x ∈ m.finds, x.place ∈ t.rooms ∧ x.grants ∉ t.held ∧ x.grants ∉ hard ∧ Allowed x.needs x.without t.held ∧
      u.rooms = t.rooms ∧ ∀ f, f ∈ u.held ↔ f ∈ t.held ∨ f = x.grants) := by
  unfold next? at h
  split at h
  · rename_i d found
    cases h
    have mem := List.mem_of_find?_eq_some found
    have ok := List.find?_some found
    simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
      Bool.and_eq_false_iff,decide_eq_false_iff_not] at ok
    refine .inl ⟨d,mem,ok.1.1,ok.1.2,?_,fun p => mem_enter mem,fun f => mem_gain (sets_known mem)⟩
    rcases ok.2 with a | b
    · exact .inl a
    · right
      apply Classical.byContradiction
      intro no
      have : d.sets.all t.held.contains = true := by
        simp only [List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
        intro f hf
        exact Classical.byContradiction fun n => no ⟨f,hf,n⟩
      simp_all
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨x,found,rfl⟩ := h
    have mem := List.mem_of_find?_eq_some found
    have ok := List.find?_some found
    simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at ok
    refine .inr ⟨x,mem,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,rfl,fun f => ?_⟩
    rw [mem_gain (grant_known mem),List.mem_singleton]

/-- The number of rooms and facts that the tour still lacks. -/
def lacks (m : AreaMap P F) (t : Tour P F) : Nat :=
  m.doors.countP (fun d => !t.rooms.contains d.dst) + m.facts.countP (fun f => !t.held.contains f)

theorem count_lt {A : Type} {p q : A → Bool} {l : List A} (sub : ∀ x ∈ l, p x = true → q x = true)
    {a : A} (mem : a ∈ l) (now : q a = true) (gone : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    have le : l.countP p ≤ l.countP q := List.countP_mono_left fun x hx => sub x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [List.countP_cons,now,gone]; simp; omega
    · have := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) mem
      have one := sub b List.mem_cons_self
      simp only [List.countP_cons]
      cases hp : p b
      · simp; omega
      · simp [one hp]; omega

theorem next_lacks {hard : List F} {t u : Tour P F} (h : t.next? m hard = some u) : lacks m u < lacks m t := by
  rcases next_cases h with ⟨d,mem,_,_,new,rooms,held⟩ | ⟨x,mem,_,new,_,_,rooms,held⟩
  · have a : m.doors.countP (fun d => !u.rooms.contains d.dst) ≤ m.doors.countP (fun d => !t.rooms.contains d.dst) :=
      List.countP_mono_left fun e _ => by simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not,rooms]; exact fun n h => n (.inl h)
    have b : m.facts.countP (fun f => !u.held.contains f) ≤ m.facts.countP (fun f => !t.held.contains f) :=
      List.countP_mono_left fun e _ => by simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not,held]; exact fun n h => n (.inl h)
    rcases new with out | ⟨f,set,out⟩
    · have : m.doors.countP (fun d => !u.rooms.contains d.dst) < m.doors.countP (fun d => !t.rooms.contains d.dst) :=
        count_lt (fun e _ => by simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not,rooms]; exact fun n h => n (.inl h)) mem
          (by simpa using out) (by simp [rooms])
      unfold lacks; omega
    · have : m.facts.countP (fun f => !u.held.contains f) < m.facts.countP (fun f => !t.held.contains f) :=
        count_lt (fun e _ => by simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not,held]; exact fun n h => n (.inl h)) (sets_known mem f set)
          (by simpa using out) (by simp [held,set])
      unfold lacks; omega
  · have : m.facts.countP (fun f => !u.held.contains f) < m.facts.countP (fun f => !t.held.contains f) :=
      count_lt (fun e _ => by simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not,held]; exact fun n h => n (.inl h))
        (grant_known mem _ List.mem_cons_self) (by simpa using new) (by simp [held])
    unfold lacks; rw [rooms]; omega

variable (m)

/-- Open every room and take every free fact, until nothing is left. -/
def settle (hard : List F) (t : Tour P F) : Tour P F :=
  match _h : t.next? m hard with
  | some u => settle hard u
  | none => t
termination_by lacks m t
decreasing_by exact next_lacks _h

theorem settle_induct (hard : List F) (good : Tour P F → Prop)
    (keep : ∀ t u, good t → t.next? m hard = some u → good u) (t : Tour P F) (h : good t) :
    good (settle m hard t) ∧ (settle m hard t).next? m hard = none := by
  fun_induction settle m hard t with
  | case1 t u found ih => exact ih (keep t u h found)
  | case2 t found => exact ⟨h,found⟩

end Tour

/-- One action is one real choice. Between two choices the player gets all free facts. -/
def tours (start : P) (held : List F := []) : System (Tour P F) F Empty :=
  let hard := m.choices
  { initial := Tour.settle m hard ⟨[start],m.gain held []⟩
    step := fun t f => if hard.contains f && !t.held.contains f && m.finds.any fun x =>
        x.grants = f && t.rooms.contains x.place && decide (Allowed x.needs x.without t.held) then
      some ⟨Tour.settle m hard ⟨t.rooms,m.gain t.held [f]⟩,[]⟩ else none }

/-- Some open room and the facts meet the goal. -/
def Goal.tour (g : Goal P F) (t : Tour P F) : Bool := t.rooms.any fun p => g.met ⟨p,t.held⟩

/-- After a final fact the player can miss free facts for good. A goal is then clear only if it asks for choices alone. -/
def Goal.clear (g : Goal P F) : Bool :=
  m.final.isEmpty || (g.places.isEmpty && g.facts.all fun l => l.all m.choices.contains)

section Search
variable [Hashable P] [Hashable F]

/-- Can the player reach the goal? `none` means that the map does not fit (see `roams`). -/
def reaches? (start : P) (goal : Goal P F) (held : List F := []) : Option Bool :=
  if m.roams then match (m.tours start held).findRoute m.choices m.choices.length goal.tour with
    | .found _ => some true
    | .unreachable => some false
    | _ => none
  else none

/-- Can the player always still reach the goal, whatever happened before? `none` means that the map or the goal
does not fit (see `roams` and `Goal.clear`). -/
def alwaysReaches? (start : P) (goal : Goal P F) (held : List F := []) : Option Bool :=
  if m.roams && goal.clear m then match (m.tours start held).recovery m.choices m.choices.length goal.tour with
    | .safe _ => some true
    | .trapped _ => some false
    | _ => none
  else none

end Search

end AreaMap
end Gamelib
