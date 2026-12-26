
/-! Check a match in which each round removes part of the players. -/

namespace Gamelib

/-- What to do with equal results at the last place. `order` uses the input order, such as
the order in which the server received the results. `keep` lets all of them advance. `drop`
removes all of them. -/
inductive Knockout.Ties where
  | order | keep | drop
  deriving Repr, DecidableEq

/-- `places n` gives the number of players who advance from a field of `n`. -/
structure Knockout.Round where
  title : String
  places : Nat → Nat
  ties : Knockout.Ties := .order
  deriving Inhabited

namespace Knockout
variable {Id : Type}

private def sorted (rows : List (Id × Nat)) : List (Id × Nat) :=
  rows.mergeSort fun a b => a.2 ≤ b.2

/-- Players who advance, best result first. A lower number is a better result. Give each player one row,
because each row takes a place. -/
def cut (ties : Ties) (places : Nat) (rows : List (Id × Nat)) : List (Id × Nat) :=
  let best := sorted rows
  match ties with
  | .order => best.take places
  | .keep => match best[places-1]? with
    | some last => if places = 0 then [] else best.filter (·.2 ≤ last.2)
    | none => best
  | .drop => match best[places]? with
    | some first => best.filter (·.2 < first.2)
    | none => best

private theorem sorted_perm (rows : List (Id × Nat)) : (sorted rows).Perm rows :=
  List.mergeSort_perm ..

private theorem sorted_pairwise (rows : List (Id × Nat)) :
    (sorted rows).Pairwise fun a b => a.2 ≤ b.2 := by
  have h := List.pairwise_mergeSort (le := fun (a b : Id × Nat) => decide (a.2 ≤ b.2))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) rows
  simpa [sorted] using h

theorem mem_of_mem_cut {ties : Ties} {places : Nat} {rows : List (Id × Nat)} {x : Id × Nat}
    (h : x ∈ cut ties places rows) : x ∈ rows := by
  rw [← (sorted_perm rows).mem_iff]
  unfold cut at h
  dsimp only at h
  split at h
  · exact List.mem_of_mem_take h
  · split at h
    · split at h
      · simp at h
      · exact (List.mem_filter.mp h).1
    · exact h
  · split at h
    · exact (List.mem_filter.mp h).1
    · exact h

/-- Nobody who leaves has a better result than a player who advances. -/
theorem cut_fair {ties : Ties} {places : Nat} {rows : List (Id × Nat)} {x y : Id × Nat}
    (hx : x ∈ cut ties places rows) (hy : y ∈ rows) (gone : y ∉ cut ties places rows) :
    x.2 ≤ y.2 := by
  rw [← (sorted_perm rows).mem_iff] at hy
  have order := sorted_pairwise rows
  unfold cut at hx gone
  dsimp only at hx gone
  split at hx
  · rw [← List.take_append_drop places (sorted rows)] at hy order
    rcases List.mem_append.mp hy with h | h
    · exact absurd h gone
    · exact (List.pairwise_append.mp order).2.2 x hx y h
  · split at hx
    · split at hx
      · simp at hx
      · simp_all; omega
    · simp_all
  · split at hx
    · simp_all; omega
    · simp_all

/-- Input order gives exactly the planned number of places. -/
theorem cut_order_length (places : Nat) (rows : List (Id × Nat)) :
    (cut .order places rows).length = min places rows.length := by
  simp [cut,(sorted_perm rows).length_eq]

/-- `keep` never advances fewer players than planned. -/
theorem le_cut_keep (places : Nat) (rows : List (Id × Nat)) :
    min places rows.length ≤ (cut .keep places rows).length := by
  have size := (sorted_perm rows).length_eq
  have order := sorted_pairwise rows
  unfold cut
  dsimp only
  split
  · rename_i last hit
    split
    · omega
    · obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
      have all : ∀ x ∈ (sorted rows).take places, x.2 ≤ last.2 := by
        intro x mem
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
        simp only [List.length_take] at hi
        rw [List.getElem_take,← eq]
        rcases Nat.lt_or_ge i (places-1) with h | h
        · exact (List.pairwise_iff_getElem.mp order) _ _ _ _ h
        · have : i = places-1 := by omega
          subst this; exact Nat.le_refl _
      have sub := ((List.take_sublist places (sorted rows)).filter (·.2 ≤ last.2)).length_le
      rw [List.filter_eq_self.mpr (by simpa using all)] at sub
      simpa [size] using sub
  · omega

/-- `drop` never advances more players than planned. -/
theorem cut_drop_le (places : Nat) (rows : List (Id × Nat)) :
    (cut .drop places rows).length ≤ places := by
  have order := sorted_pairwise rows
  unfold cut
  dsimp only
  split
  · rename_i first hit
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have none : ((sorted rows).drop places).filter (·.2 < first.2) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x mem
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      simp only [List.length_drop] at hi
      simp only [List.getElem_drop,decide_eq_true_eq,Nat.not_lt,← eq]
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · simp
      · exact (List.pairwise_iff_getElem.mp order) _ _ _ _ (by omega)
    have split := congrArg (fun l => (l.filter (·.2 < first.2)).length)
      (List.take_append_drop places (sorted rows))
    simp only [List.filter_append,none,List.append_nil] at split
    rw [← split]
    exact Nat.le_trans (List.length_filter_le ..) (by simp; omega)
  · rename_i none
    exact List.getElem?_eq_none_iff.mp none

/-- Problems in a list of rounds for one number of entrants. Round numbers start at zero. -/
inductive Issue where
  | nobodyOut (round field : Nat)
  | nobodyIn (round field : Nat)
  | winners (count : Nat)
  deriving Repr, DecidableEq

/-- The number of players before each round and after the last one, without ties. -/
def counts (rounds : List Round) (entrants : Nat) : List Nat :=
  rounds.foldl (init := [entrants]) (fun acc r => acc ++ [min (r.places (acc.getLast?.getD 0)) (acc.getLast?.getD 0)])

/-- List rounds that remove nobody or everybody. The last round must leave `winners` players. -/
def issues (rounds : List Round) (entrants : Nat) (winners : Nat := 1) : List Issue :=
  let field := counts rounds entrants
  let steps := (field.zip (field.drop 1)).zipIdx.filterMap fun ((a,b),i) =>
    if a = 0 then none else if b = 0 then some (Issue.nobodyIn i a)
    else if b = a then some (.nobodyOut i a) else none
  let last := field.getLast?.getD 0
  steps ++ if last = winners then [] else [.winners last]

/-- Play all rounds. `results i players` gives the result of each player in round `i`.
The output lists the players after each round. A player without a result is out. The check ignores a result
of a player who is out and a second result of one player. -/
def play [DecidableEq Id] (rounds : List Round) (results : Nat → List Id → List (Id × Nat)) (entrants : List Id) :
    List (List Id) :=
  ((rounds.zipIdx.foldl (init := (entrants,[])) fun (field,log) (r,i) =>
    let rows := ((results i field).filter fun row => field.contains row.1).eraseDupsBy fun a b => a.1 == b.1
    let next := (cut r.ties (r.places field.length) rows).map Prod.fst
    (next,next :: log)).2).reverse

/-- Players of the teams that advance from a team round, in input order. A higher score is
better. `places` counts teams, so give each team one score. `members` gives the team of each player. -/
def teamCut {T : Type} [DecidableEq T] (ties : Ties) (places : Nat) (scores : List (T × Nat))
    (members : List (Id × T)) : List Id :=
  let top := (scores.map Prod.snd).foldl max 0
  let kept := (cut ties places (scores.map fun (t,n) => (t,top-n))).map Prod.fst
  (members.filter fun m => kept.contains m.2).map Prod.fst

theorem mem_teamCut {T : Type} [DecidableEq T] {ties : Ties} {places : Nat} {scores : List (T × Nat)}
    {members : List (Id × T)} {x : Id} (h : x ∈ teamCut ties places scores members) :
    ∃ t n, (x,t) ∈ members ∧ (t,n) ∈ scores := by
  simp only [teamCut,List.mem_map,List.mem_filter,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨y,t⟩,⟨mem,⟨u,k⟩,hk,rfl⟩,rfl⟩ := h
  obtain ⟨⟨v,n⟩,hv,eq⟩ := List.mem_map.mp (mem_of_mem_cut hk)
  cases eq
  exact ⟨_,n,mem,hv⟩

end Knockout
end Gamelib
