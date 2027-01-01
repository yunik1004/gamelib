import Gamelib.Verification.Balance.Lab

/-! Decide a claim about many matches, and stop as soon as no other match can change the answer. If no match gives more than `most` points, the answer is the one of the complete run, see
`Claim.verdict_eq`. So a claim with many matches costs little if its limit is far away. The run checks this promise for each match that it plays and gives no answer if one breaks it. A claim whose
result is near its limit still plays almost all matches. -/

namespace Gamelib.Lab

/-- A claim about the points of `n` matches. The match with number `k` gives `play k` points, and must not give more than `most`. With `most := 2`, a win is two points and a draw one. `holds` judges
the sum of all points. -/
structure Claim where
  n : Nat
  play : Nat → Nat
  holds : Nat → Bool
  most : Nat := 1

namespace Claim
variable (c : Claim)

/-- The points of the first `k` matches. -/
def points (k : Nat) : Nat := ((List.range k).map c.play).sum
/-- The answer of the complete run, without an early end. -/
def whole : Bool := c.holds (c.points c.n)
/-- No result of `rest` other matches changes the answer. -/
def settled (points rest : Nat) : Bool := (List.range (c.most*rest+1)).all fun k => c.holds (points+k) == c.holds points

/-- `batch k b` plays the matches `k` to `k+b-1`. -/
private def run (batch : Nat → Nat → List Nat) (block : Nat) : Nat → Nat → Nat → Option Bool
  | 0,_,points => some (c.holds points)
  | m+1,k,points =>
    if c.settled points (c.n-k) then some (c.holds points) else
      let b := min (max 1 block) (c.n-k)
      let l := batch k b
      if l.all (· ≤ c.most) then run batch block m (k+b) (points+l.sum) else none

/-- The answer of the claim, or `none` if a match gave more than `most` points. The matches run in blocks, each one with at most `tasks` workers, and the run ends after the first block that settles
the answer. The matches after this block are not played, so the run cannot see a broken promise there. -/
@[inline] def answer (block : Nat := 16) (tasks : Nat := 8) : Option Bool := c.run (fun k b => sweep b (fun i => c.play (k+i)) tasks) block (c.n+1) 0 0
/-- Whether the claim holds. No answer counts as no. Use `answer` if the claim must be false, such as `c.answer == some false`. -/
@[inline] def verdict (block : Nat := 16) (tasks : Nat := 8) : Bool := c.answer block tasks == some true
/-- Why the claim does not hold. -/
@[inline] def issue? (name : String) (block : Nat := 16) (tasks : Nat := 8) : Option String := match c.answer block tasks with
  | some true => none
  | some false => some s!"{name}: the claim does not hold."
  | none => some s!"{name}: a match gave more than {c.most} points, so the claim has no answer. Correct `most`."

private theorem points_add (k b : Nat) : c.points (k+b) = c.points k + ((List.range b).map fun i => c.play (k+i)).sum := by
  simp [points,List.range_add,Function.comp_def]

private theorem points_le (h : ∀ k, k < c.n → c.play k ≤ c.most) : ∀ b k, k+b ≤ c.n → c.points (k+b) ≤ c.points k + c.most*b
  | 0,k,_ => by simp
  | b+1,k,le => by
    have one := h (k+b) (by omega)
    have rest := points_le h b k (by omega)
    have step : c.points (k+(b+1)) = c.points (k+b) + c.play (k+b) := by rw [← Nat.add_assoc,points_add c (k+b) 1]; simp [List.range_succ]
    rw [step,Nat.mul_succ]; omega

private theorem run_eq (h : ∀ k, k < c.n → c.play k ≤ c.most) (block tasks : Nat) :
    ∀ m k, k ≤ c.n → c.n < k+m → c.run (fun k b => sweep b (fun i => c.play (k+i)) tasks) block m k (c.points k) = some c.whole
  | 0,k,le,lt => by omega
  | m+1,k,le,lt => by
    simp only [run]
    split
    · rename_i sure
      simp only [settled,List.all_eq_true,beq_iff_eq,List.mem_range] at sure
      have more : c.points k ≤ c.points c.n := by
        have := points_add c k (c.n-k); rw [Nat.add_sub_cancel' le] at this; omega
      have most := points_le c h (c.n-k) k (by omega)
      rw [Nat.add_sub_cancel' le] at most
      have := sure (c.points c.n-c.points k) (by omega)
      rw [Nat.add_sub_cancel' more] at this
      exact congrArg some this.symm
    · rename_i open_
      have left : 0 < c.n-k := by
        apply Nat.pos_of_ne_zero
        intro none_
        simp [settled,none_] at open_
      rw [ite_eq_left (by
        rw [sweep_eq,List.all_eq_true]
        intro x at_
        simp only [List.mem_map,List.mem_range] at at_
        obtain ⟨i,lt,rfl⟩ := at_
        simpa using h (k+i) (by omega)),sweep_eq,← points_add]
      exact run_eq h block tasks m _ (by omega) (by omega)

/-- If no match gives more than `most` points, the early end does not change the answer. -/
theorem answer_eq (h : ∀ k, k < c.n → c.play k ≤ c.most) (block tasks : Nat) : c.answer block tasks = some c.whole :=
  run_eq c h block tasks (c.n+1) 0 (by omega) (by omega)
theorem verdict_eq (h : ∀ k, k < c.n → c.play k ≤ c.most) (block tasks : Nat) : c.verdict block tasks = c.whole := by
  rw [verdict,answer_eq c h]; cases c.whole <;> rfl

/-- A claim about the mean percent of several samples with `n` matches each, such as one player with three crews. Match `k` of a sample gives two points for a win and one for a draw. The samples
play in turn, so each block reads all of them. -/
def about (samples : List (Nat → Nat)) (n : Nat) (holds : Rat → Bool) : Claim where
  n := n*samples.length
  play k := match samples[k%samples.length]? with | some f => f (k/samples.length) | none => 0
  holds points := holds (100*(points : Rat)/(2*n*samples.length : Nat))
  most := 2

theorem about_eq (samples : List (Nat → Nat)) (n : Nat) (holds : Rat → Bool) (h : ∀ f ∈ samples, ∀ k, f k ≤ 2) (block tasks : Nat) :
    (about samples n holds).verdict block tasks = (about samples n holds).whole := by
  apply verdict_eq
  intro k _
  simp only [about]
  split
  · rename_i f at_
    exact h f (List.mem_of_getElem? at_) _
  · omega
end Claim

/-- The verdicts of several claims, which run at the same time. -/
@[inline] def verdicts (l : List Claim) (block : Nat := 16) (tasks : Nat := 8) : List Bool := parallel l (·.verdict block tasks) tasks

/-- If no match gives more points than its claim allows, all claims together also give the answers of the complete runs. -/
theorem verdicts_eq (l : List Claim) (h : ∀ c ∈ l, ∀ k, k < c.n → c.play k ≤ c.most) (block tasks : Nat) : verdicts l block tasks = l.map (·.whole) := by
  rw [verdicts,parallel_eq]
  exact List.map_congr_left fun c hc => c.verdict_eq (h c hc) block tasks

end Gamelib.Lab
