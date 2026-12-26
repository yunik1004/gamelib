import Gamelib.Core.Foundation.Lists

/-! Find the smallest sets of things that suffice for a goal: clues for a proof, keys for a door, skills for a level or parts of a recipe.

A rule tells whether a list of things suffices. More things must never hurt, and order and repeats must not matter (`Monotone`). Then
`smallest_least` proves that each result is as small as possible, and `smallest_complete` proves that no other smallest set exists.
The search leaves a branch as soon as the things that remain cannot suffice. The number of smallest sets itself can still grow very fast. -/

namespace Gamelib.Needed
variable {A : Type}

/-- More things never hurt. Order and repeats do not matter. -/
def Monotone (enough : List A → Bool) : Prop := ∀ s t, (∀ a ∈ s, a ∈ t) → enough s = true → enough t = true

variable [DecidableEq A] (enough : List A → Bool)

/-- The list without one thing. -/
def drop (l : List A) (a : A) : List A := l.filter (· ≠ a)

omit [DecidableEq A] in
theorem Monotone.congr {enough : List A → Bool} (mono : Monotone enough) {s t : List A} (same : ∀ a, a ∈ s ↔ a ∈ t) :
    enough s = enough t := by
  rw [Bool.eq_iff_iff]
  exact ⟨mono s t fun a => (same a).mp,mono t s fun a => (same a).mpr⟩

theorem mem_drop {l : List A} {a b : A} : b ∈ drop l a ↔ b ∈ l ∧ b ≠ a := by simp [drop]

/-- The list suffices, and it no longer does without any one of its things. -/
def tight (s : List A) : Bool := enough s && s.all fun a => !enough (drop s a)

private def grow (taken : List A) : List A → List (List A)
  | [] => if tight enough taken then [taken] else []
  | a :: rest =>
    if enough taken then if tight enough taken then [taken] else []
    else if enough (taken ++ a :: rest) then grow (taken ++ [a]) rest ++ grow taken rest else []

/-- All smallest lists of things that suffice, in the order of `all`. An empty result means that not even all things suffice.
The result `[[]]` means that the goal needs nothing. -/
def smallest (all : List A) : List (List A) := grow enough [] all.eraseDups

/-- Things that every way needs. The loss of one of them alone makes the goal impossible. If `all` does not suffice, this holds for each thing. -/
def vital (all : List A) : List A := all.eraseDups.filter fun a => !enough (drop all a)

/-- Things that no smallest set uses. The player can miss all of them. -/
def spare (all : List A) : List A :=
  let ways := smallest enough all
  all.eraseDups.filter fun a => !ways.any (·.contains a)

variable {enough}

private theorem grow_tight {taken rest s : List A} (h : s ∈ grow enough taken rest) :
    tight enough s = true ∧ ∀ a ∈ s, a ∈ taken ∨ a ∈ rest := by
  induction rest generalizing taken with
  | nil =>
    simp only [grow] at h
    split at h
    · rw [List.mem_singleton] at h; subst h; exact ⟨by assumption,fun _ h => .inl h⟩
    · cases h
  | cons b rest ih =>
    simp only [grow] at h
    split at h
    · split at h
      · rw [List.mem_singleton] at h; subst h; exact ⟨by assumption,fun _ h => .inl h⟩
      · cases h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨t,sub⟩ := ih h
          refine ⟨t,fun a ha => ?_⟩
          rcases sub a ha with k | k
          · rcases List.mem_append.mp k with k | k
            · exact .inl k
            · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp k)))
          · exact .inr (List.mem_cons_of_mem _ k)
        · obtain ⟨t,sub⟩ := ih h
          exact ⟨t,fun a ha => (sub a ha).imp id (List.mem_cons_of_mem _)⟩
      · cases h

private theorem tight_iff {s : List A} : tight enough s = true ↔ enough s = true ∧ ∀ a ∈ s, enough (drop s a) = false := by
  simp [tight]

private theorem grow_finds (mono : Monotone enough) {rest t : List A} (sub : t.Sublist rest) (taken : List A)
    (good : tight enough (taken ++ t) = true) (new : (taken ++ rest).Nodup) : (taken ++ t) ∈ grow enough taken rest := by
  obtain ⟨yes,least⟩ := tight_iff.mp good
  induction rest generalizing taken t with
  | nil =>
    rw [List.sublist_nil.mp sub,List.append_nil] at good ⊢
    simp [grow,good]
  | cons b rest ih =>
    simp only [grow]
    by_cases now : enough taken = true
    · -- What is taken already suffices, so the rest of a smallest list is empty.
      have : t = [] := by
        cases t with
        | nil => rfl
        | cons a t =>
          exfalso
          have inside : a ∈ b :: rest := sub.subset List.mem_cons_self
          have apart : a ∉ taken := fun h => (List.nodup_append.mp new).2.2 a h a inside rfl
          have no := least a (by simp)
          rw [mono taken _ (fun x hx => mem_drop.mpr ⟨List.mem_append_left _ hx,fun e => apart (by subst e; exact hx)⟩) now] at no
          cases no
      subst this
      rw [List.append_nil] at good ⊢
      simp [now,good]
    · have all : enough (taken ++ b :: rest) = true := mono _ _ (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (sub.subset h)) yes
      simp only [now,all,ite_true,Bool.false_eq_true,ite_false]
      rw [List.mem_append]
      cases sub with
      | cons _ sub =>
        right
        exact ih sub taken good (new.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _))) yes least
      | @cons_cons t _ _ sub =>
        left
        have shift : ∀ l : List A, taken ++ b :: l = (taken ++ [b]) ++ l := fun l => by simp
        rw [shift t] at good yes least ⊢
        rw [shift rest] at new
        exact ih sub (taken ++ [b]) good new yes least

/-- Each list that suffices holds one of the smallest lists. So no smallest set is missing. -/
theorem smallest_complete (mono : Monotone enough) {all s : List A} (sub : ∀ a ∈ s, a ∈ all) (yes : enough s = true) :
    ∃ r ∈ smallest enough all, ∀ a ∈ r, a ∈ s := by
  -- Take things away until each one counts.
  have least : ∀ n (s : List A), s.length ≤ n → enough s = true → ∃ t, tight enough t = true ∧ ∀ a ∈ t, a ∈ s := by
    intro n
    induction n with
    | zero =>
      intro s h yes
      have : s = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
      subst this
      exact ⟨[],tight_iff.mpr ⟨yes,by simp⟩,by simp⟩
    | succ n ih =>
      intro s h yes
      by_cases can : ∃ a ∈ s, enough (drop s a) = true
      · obtain ⟨a,mem,ok⟩ := can
        have shorter : (drop s a).length < s.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨a,mem,by simp⟩
        obtain ⟨t,good,inside⟩ := ih (drop s a) (by omega) ok
        exact ⟨t,good,fun b hb => (mem_drop.mp (inside b hb)).1⟩
      · exact ⟨s,tight_iff.mpr ⟨yes,fun a mem => Bool.eq_false_iff.mpr fun ok => can ⟨a,mem,ok⟩⟩,fun _ h => h⟩
  obtain ⟨t,good,inside⟩ := least _ s (Nat.le_refl _) yes
  -- Bring it into the order of `all`.
  let r := all.eraseDups.filter fun a => t.contains a
  have same : ∀ a, a ∈ r ↔ a ∈ t := fun a => by
    simp only [r,List.mem_filter,List.mem_eraseDups,List.contains_eq_mem,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub a (inside a h),h⟩⟩
  have fits : tight enough ([] ++ r) = true := by
    obtain ⟨yes,least⟩ := tight_iff.mp good
    rw [List.nil_append]
    refine tight_iff.mpr ⟨by rw [mono.congr same]; exact yes,fun a ha => ?_⟩
    rw [mono.congr (t := drop t a) fun b => by rw [mem_drop,mem_drop,same]]
    exact least a ((same a).mp ha)
  refine ⟨r,?_,fun a h => inside a ((same a).mp h)⟩
  exact grow_finds mono List.filter_sublist [] fits (by simpa using eraseDups_nodup all)

/-- Each result suffices, and it comes from `all`. -/
theorem smallest_sound {all r : List A} (h : r ∈ smallest enough all) : enough r = true ∧ ∀ a ∈ r, a ∈ all := by
  obtain ⟨good,sub⟩ := grow_tight h
  exact ⟨(tight_iff.mp good).1,fun a ha => by simpa using sub a ha⟩

/-- A list that suffices and stays inside a result has all things of the result. -/
theorem smallest_least (mono : Monotone enough) {all r s : List A} (h : r ∈ smallest enough all) (yes : enough s = true)
    (sub : ∀ a ∈ s, a ∈ r) : ∀ a ∈ r, a ∈ s := by
  intro a ha
  apply Classical.byContradiction
  intro no
  have := (tight_iff.mp (grow_tight h).1).2 a ha
  rw [mono s _ (fun b hb => mem_drop.mpr ⟨sub b hb,fun e => no (by subst e; exact hb)⟩) yes] at this
  cases this

/-- A vital thing is in each list that suffices, and only vital things are. -/
theorem mem_vital (mono : Monotone enough) {all : List A} {a : A} (mem : a ∈ all) :
    a ∈ vital enough all ↔ ∀ s, (∀ b ∈ s, b ∈ all) → enough s = true → a ∈ s := by
  simp only [vital,List.mem_filter,List.mem_eraseDups,mem,true_and,Bool.not_eq_true']
  constructor
  · intro no s sub yes
    apply Classical.byContradiction
    intro out
    rw [mono s _ (fun b hb => mem_drop.mpr ⟨sub b hb,fun e => out (by subst e; exact hb)⟩) yes] at no
    cases no
  · intro each
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (mem_drop.mp (each _ (fun b hb => (mem_drop.mp hb).1) yes)).2 rfl

/-- The loss of a spare thing never hurts: whatever suffices also does without it. -/
theorem mem_spare (mono : Monotone enough) {all : List A} {a : A} (mem : a ∈ all) :
    a ∈ spare enough all ↔ ∀ s, (∀ b ∈ s, b ∈ all) → enough s = true → enough (drop s a) = true := by
  simp only [spare,List.mem_filter,List.mem_eraseDups,mem,true_and,Bool.not_eq_true',List.any_eq_false,List.contains_eq_mem,
    decide_eq_true_eq]
  constructor
  · intro none s sub yes
    obtain ⟨r,found,inside⟩ := smallest_complete mono sub yes
    exact mono r _ (fun b hb => mem_drop.mpr ⟨inside b hb,fun e => none r found (by subst e; exact hb)⟩) (smallest_sound found).1
  · intro each r found has
    have ok := smallest_sound found
    have no := (tight_iff.mp (grow_tight found).1).2 a has
    rw [each r ok.2 ok.1] at no
    cases no

end Gamelib.Needed
