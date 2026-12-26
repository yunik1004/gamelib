/-! Choose one action for each entry of a list with the least sum of costs. An action can depend on a state that earlier actions left behind, for example the place of a hand.
The search keeps the cheapest way into each state. `best?_least` proves that no other way is cheaper, and `blocked_sound` proves that a blocked prefix has no way at all.
The time grows with the number of different states at one entry, so round a state as far as the rules allow. -/

namespace Gamelib.LeastPath
variable {S N A : Type}

/-- `moves` lists the actions for one entry in one state, each with the next state and its cost. -/
abbrev Moves (S N A : Type) := N → S → List (A × S × Nat)

/-- A way through all entries: one allowed action for each entry, the last state and the sum of the costs. -/
inductive Way (moves : Moves S N A) (start : S) : List N → List A → S → Nat → Prop where
  | nil : Way moves start [] [] start 0
  | snoc {ns as s c n a t d} (before : Way moves start ns as s c) (move : (a,t,d) ∈ moves n s) :
      Way moves start (ns ++ [n]) (as ++ [a]) t (c+d)

/-- The cheapest known way into `state`. `path` holds the actions with the last one first. -/
structure Row (S A : Type) where
  state : S
  cost : Nat
  path : List A
  deriving Repr, DecidableEq, Inhabited

variable [DecidableEq S]

/-- Add a row, or keep the cheaper one of two rows with the same state. A tie keeps the older row. -/
def put (r : Row S A) : List (Row S A) → List (Row S A)
  | [] => [r]
  | x :: l => if x.state = r.state then (if r.cost < x.cost then r :: l else x :: l) else x :: put r l

def advance (moves : Moves S N A) (table : List (Row S A)) (n : N) : List (Row S A) :=
  (table.flatMap fun r => (moves n r.state).map fun m => ⟨m.2.1,r.cost+m.2.2,m.1 :: r.path⟩).foldl (fun t r => put r t) []

/-- The cheapest way into each state after all entries. -/
def table (moves : Moves S N A) (start : S) (ns : List N) : List (Row S A) := ns.foldl (advance moves) [⟨start,0,[]⟩]

def cheapest : List (Row S A) → Option (Row S A)
  | [] => none
  | r :: l => some (l.foldl (fun a b => if b.cost < a.cost then b else a) r)

/-- The actions of a cheapest way in the order of the entries, with the sum of the costs. The answer is `none` if no way exists. -/
def best? (moves : Moves S N A) (start : S) (ns : List N) : Option (List A × Nat) := (cheapest (table moves start ns)).map fun r => (r.path.reverse,r.cost)

/-- The position of the first entry without an allowed action, whatever the earlier actions are. -/
def blocked (moves : Moves S N A) (start : S) (ns : List N) : Option Nat := go [⟨start,0,[]⟩] 0 ns
where
  go (t : List (Row S A)) (i : Nat) : List N → Option Nat
    | [] => none
    | n :: ns => let t := advance moves t n; if t.isEmpty then some i else go t (i+1) ns

private theorem put_mem {r y : Row S A} {l : List (Row S A)} (h : y ∈ put r l) : y = r ∨ y ∈ l := by
  induction l with
  | nil => simpa [put] using h
  | cons x l ih =>
    unfold put at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · exact .inr h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (ih h).imp id (List.mem_cons_of_mem _)

private theorem put_has (r : Row S A) (l : List (Row S A)) : ∃ y ∈ put r l, y.state = r.state ∧ y.cost ≤ r.cost := by
  induction l with
  | nil => exact ⟨r,by simp [put],rfl,Nat.le_refl _⟩
  | cons x l ih =>
    unfold put
    split
    · split
      · exact ⟨r,List.mem_cons_self,rfl,Nat.le_refl _⟩
      · exact ⟨x,List.mem_cons_self,‹_›,by omega⟩
    · obtain ⟨y,m,h⟩ := ih
      exact ⟨y,List.mem_cons_of_mem _ m,h⟩

private theorem put_keeps (r : Row S A) {x : Row S A} {l : List (Row S A)} (h : x ∈ l) :
    ∃ y ∈ put r l, y.state = x.state ∧ y.cost ≤ x.cost := by
  induction l with
  | nil => cases h
  | cons z l ih =>
    unfold put
    rcases List.mem_cons.mp h with rfl | h
    · split
      · split
        · exact ⟨r,List.mem_cons_self,by simp_all,by omega⟩
        · exact ⟨x,List.mem_cons_self,rfl,Nat.le_refl _⟩
      · exact ⟨x,List.mem_cons_self,rfl,Nat.le_refl _⟩
    · split
      · split
        · exact ⟨x,List.mem_cons_of_mem _ h,rfl,Nat.le_refl _⟩
        · exact ⟨x,List.mem_cons_of_mem _ h,rfl,Nat.le_refl _⟩
      · obtain ⟨y,m,k⟩ := ih h
        exact ⟨y,List.mem_cons_of_mem _ m,k⟩

private theorem fold_mem {rows t : List (Row S A)} {y : Row S A} (h : y ∈ rows.foldl (fun t r => put r t) t) : y ∈ rows ∨ y ∈ t := by
  induction rows generalizing t with
  | nil => exact .inr h
  | cons r rows ih =>
    rcases ih h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases put_mem h with rfl | h
      · exact .inl List.mem_cons_self
      · exact .inr h

private theorem fold_has {rows t : List (Row S A)} {x : Row S A} (h : x ∈ rows ∨ x ∈ t) :
    ∃ y ∈ rows.foldl (fun t r => put r t) t, y.state = x.state ∧ y.cost ≤ x.cost := by
  induction rows generalizing t x with
  | nil => exact ⟨x,h.resolve_left (by simp),rfl,Nat.le_refl _⟩
  | cons r rows ih =>
    have next : ∀ {z : Row S A}, (z ∈ put r t ∧ z.state = x.state ∧ z.cost ≤ x.cost) →
        ∃ y ∈ rows.foldl (fun t r => put r t) (put r t), y.state = x.state ∧ y.cost ≤ x.cost := by
      rintro z ⟨m,e,c⟩
      obtain ⟨y,m,e',c'⟩ := ih (.inr m)
      exact ⟨y,m,e'.trans e,Nat.le_trans c' c⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨z,h⟩ := put_has x t; exact next h
      · exact ih (.inl h)
    · obtain ⟨z,h⟩ := put_keeps r h; exact next h

private theorem table_snoc (moves : Moves S N A) (start : S) (ns : List N) (n : N) :
    table moves start (ns ++ [n]) = advance moves (table moves start ns) n := by simp [table]

/-- Each row of the table is a real way. -/
theorem table_sound (moves : Moves S N A) (start : S) (ns : List N) :
    ∀ r ∈ table moves start ns, Way moves start ns r.path.reverse r.state r.cost := by
  generalize e : ns.reverse = rev
  induction rev generalizing ns with
  | nil =>
    obtain rfl := List.reverse_eq_nil_iff.mp e
    intro r h
    simp only [table,List.foldl_nil,List.mem_singleton] at h
    subst h; exact .nil
  | cons n rev ih =>
    obtain rfl : ns = rev.reverse ++ [n] := by rw [← List.reverse_reverse ns,e]; simp
    intro r h
    rw [table_snoc,advance] at h
    have h := (fold_mem h).resolve_right (by simp)
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,t,d⟩,hm,rfl⟩ := List.mem_map.mp h
    simpa using (ih _ (by simp) p hp).snoc hm

/-- The table knows a way into the last state of each way that costs no more. -/
theorem table_least (moves : Moves S N A) (start : S) {ns : List N} {as : List A} {s : S} {c : Nat} (w : Way moves start ns as s c) :
    ∃ r ∈ table moves start ns, r.state = s ∧ r.cost ≤ c := by
  induction w with
  | nil => exact ⟨⟨start,0,[]⟩,by simp [table],rfl,Nat.le_refl _⟩
  | @snoc ns as s c n a t d _ hm ih =>
    obtain ⟨r,hr,rfl,hc⟩ := ih
    rw [table_snoc,advance]
    obtain ⟨y,m,e,k⟩ := fold_has (t := []) (rows := (table moves start ns).flatMap fun r => (moves n r.state).map fun m => ⟨m.2.1,r.cost+m.2.2,m.1 :: r.path⟩)
      (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨(a,t,d),hm,rfl⟩⟩))
    exact ⟨y,m,e,Nat.le_trans k (by simpa using hc)⟩

omit [DecidableEq S] in
private theorem cheapest_spec (l : List (Row S A)) (r : Row S A) :
    let b := l.foldl (fun a b => if b.cost < a.cost then b else a) r
    (b = r ∨ b ∈ l) ∧ b.cost ≤ r.cost ∧ ∀ x ∈ l, b.cost ≤ x.cost := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    have h := ih (if x.cost < r.cost then x else r)
    simp only [List.foldl_cons] at h ⊢
    refine ⟨?_,?_,?_⟩
    · rcases h.1 with h | h
      · by_cases k : x.cost < r.cost
        · right; rw [h,ite_eq_left k]; exact List.mem_cons_self
        · left; rw [h,ite_eq_right k]
      · exact .inr (List.mem_cons_of_mem _ h)
    · refine Nat.le_trans h.2.1 ?_; split <;> omega
    · intro y m
      rcases List.mem_cons.mp m with rfl | m
      · refine Nat.le_trans h.2.1 ?_; split <;> omega
      · exact h.2.2 y m

/-- The found actions are allowed one after another. -/
theorem best?_sound {moves : Moves S N A} {start : S} {ns : List N} {as : List A} {c : Nat} (h : best? moves start ns = some (as,c)) :
    ∃ s, Way moves start ns as s c := by
  obtain ⟨r,hr,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  refine ⟨r.state,table_sound moves start ns r ?_⟩
  cases t : table moves start ns with
  | nil => rw [t] at hr; cases hr
  | cons x l =>
    rw [t] at hr; cases hr
    exact List.mem_cons.mpr (cheapest_spec l x).1

/-- No way costs less than the found one. -/
theorem best?_least {moves : Moves S N A} {start : S} {ns : List N} {as bs : List A} {c d : Nat} {s : S} (h : best? moves start ns = some (as,c))
    (w : Way moves start ns bs s d) : c ≤ d := by
  obtain ⟨r,hr,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  obtain ⟨y,m,_,k⟩ := table_least moves start w
  cases t : table moves start ns with
  | nil => rw [t] at hr; cases hr
  | cons x l =>
    rw [t] at hr m; cases hr
    refine Nat.le_trans ?_ k
    rcases List.mem_cons.mp m with rfl | m
    · exact (cheapest_spec l y).2.1
    · exact (cheapest_spec l x).2.2 y m

/-- Without an answer, no choice of actions passes all entries. -/
theorem best?_none {moves : Moves S N A} {start : S} {ns : List N} (h : best? moves start ns = none) (as : List A) (s : S) (c : Nat) :
    ¬ Way moves start ns as s c := by
  intro w
  obtain ⟨y,m,_⟩ := table_least moves start w
  have h := Option.map_eq_none_iff.mp h
  cases t : table moves start ns with
  | nil => rw [t] at m; cases m
  | cons x l => rw [t] at h; cases h

private theorem go_sound (moves : Moves S N A) (start : S) (ns : List N) (done : List N) {i : Nat}
    (h : blocked.go moves (table moves start done) done.length ns = some i) :
    ∃ k, i = done.length + k ∧ k < ns.length ∧ table moves start (done ++ ns.take (k+1)) = [] := by
  induction ns generalizing done with
  | nil => cases h
  | cons n ns ih =>
    unfold blocked.go at h
    simp only at h
    split at h
    · cases h
      exact ⟨0,rfl,by simp,by simpa [table_snoc] using List.isEmpty_iff.mp ‹_›⟩
    · rw [← table_snoc] at h
      obtain ⟨k,e,lt,t⟩ := ih (done ++ [n]) (by simpa using h)
      exact ⟨k+1,by simp at e; omega,by simp; omega,by simpa using t⟩

/-- No choice of actions passes the entries up to a blocked position. -/
theorem blocked_sound {moves : Moves S N A} {start : S} {ns : List N} {i : Nat} (h : blocked moves start ns = some i) :
    i < ns.length ∧ ∀ as s c, ¬ Way moves start (ns.take (i+1)) as s c := by
  obtain ⟨k,e,lt,t⟩ := go_sound moves start ns [] h
  obtain rfl : i = k := by simpa using e
  refine ⟨lt,fun as s c w => ?_⟩
  obtain ⟨y,m,_⟩ := table_least moves start w
  rw [List.nil_append] at t
  rw [t] at m; cases m

end Gamelib.LeastPath
