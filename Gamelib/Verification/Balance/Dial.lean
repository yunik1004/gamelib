import Gamelib.Verification.Balance.Lab

/-! A choice of an amount, such as the number of answers in a deck, the turns that a player waits, or the level of a skill.

A design can offer an amount although one end is always right. `Dial` holds the measured result for each amount together with the noise between each two of them. `Dial.verdict` tells a best amount
inside the range from an end that is always right, from an amount that changes nothing, and from too few runs. `Dial.shift` compares the best amount between situations, such as different opponents.
The answers hold for the listed amounts, for the players that made the results, and for a design in which nothing else changes with the amount. `Lab.rivals` and `Lab.dominant` compare exact values of
choices without an order. -/

namespace Gamelib.Lab

/-- Results for a choice of an amount. A greater result is better. `amounts` rise. `noise` holds, for each two amounts, the squared standard deviation of the difference of their means. Build a dial
with `exact`, `paired`, `counted` or `mix`. A dial with an unknown noise has no entry in `noise`, and each verdict about it is `unsure`. -/
structure Dial where
  amounts : List Int
  means : Array Rat
  noise : Array (Array Rat)
  deriving Repr, DecidableEq, Inhabited

/-- What the results say about a choice of an amount. -/
inductive Pull where
  /-- The least amount is as good as each other amount, so the choice is no choice. -/
  | least
  /-- The greatest amount is as good as each other amount. -/
  | most
  /-- Both ends are as good as each amount between them, and some amount is worse: all or nothing. -/
  | either
  /-- This amount is better than both ends. -/
  | inside (amount : Int)
  /-- The amount changes nothing that counts. -/
  | flat
  /-- The runs do not decide. Play more, or accept a greater margin. -/
  | unsure
  deriving Repr, DecidableEq, Inhabited

def Pull.isInside : Pull → Bool | .inside _ => true | _ => false

/-- What the results of several situations say about one amount for all of them. -/
inductive Shift where
  /-- Each amount is worse than another one in at least one situation, so a player must adapt. -/
  | moves
  /-- This amount is good enough in each situation. -/
  | same (amount : Int)
  | unsure
  deriving Repr, DecidableEq, Inhabited

namespace Dial

/-- Results without noise, such as exact chances. -/
def exact (rows : List (Int × Rat)) : Dial :=
  {amounts := rows.map (·.1),means := (rows.map (·.2)).toArray,noise := .replicate rows.length (.replicate rows.length 0)}

/-- Results of runs. Each row holds an amount and one result for each seed, in the same order of seeds for all amounts. The noise comes from the differences on the same seed, so luck that helps all
amounts cancels. If one seed gives two duels, use their mean as one result. The noise stays unknown for rows of different lengths and for fewer than `fewest` seeds, because a few equal results do not
show that the noise is zero. -/
def paired (rows : List (Int × List Rat)) (fewest : Nat := 30) : Dial :=
  let all := (rows.map fun r => r.2.toArray).toArray
  let n := (all.getD 0 #[]).size
  let known := 2 ≤ n && fewest ≤ n && all.all (·.size = n)
  let gap (a b : Array Rat) : Rat :=
    let d := a.zipWith (· - ·) b
    let mean := d.sum/n
    (d.map fun x => (x-mean)*(x-mean)).sum/((n*(n-1) : Nat) : Rat)
  {amounts := rows.map (·.1),means := all.map fun a => a.sum/a.size,noise := if known then all.map fun a => all.map (gap a) else #[]}

/-- Won and played games of each amount, from different players or seeds. The noise of two amounts adds up. It counts one more win and one more loss, so a rate of zero or one keeps some noise. -/
def counted (rows : List (Int × Nat × Nat)) : Dial :=
  let part (won runs : Nat) : Rat := let p : Rat := (won+1 : Nat)/((runs+2 : Nat) : Rat); p*(1-p)/runs
  let all := rows.toArray
  {amounts := rows.map (·.1),means := all.map fun (_,w,n) => (w : Rat)/n,
   noise := if all.any (·.2.2 = 0) then #[] else all.mapIdx fun i (_,w,n) => all.mapIdx fun j (_,v,m) => if i = j then 0 else part w n + part v m}

/-- Measured amounts that share no runs. Each row holds an amount, its mean and the squared standard deviation of this mean, which is zero for an exact value. The noise of two amounts adds up. -/
def apart (rows : List (Int × Rat × Rat)) : Dial :=
  let all := rows.toArray
  {amounts := rows.map (·.1),means := all.map (·.2.1),noise := all.mapIdx fun i a => all.mapIdx fun j b => if i = j then 0 else a.2.2 + b.2.2}

variable (d : Dial)

def size : Nat := d.amounts.length
def mean (i : Nat) : Rat := d.means.getD i 0
def spread (i j : Nat) : Rat := (d.noise.getD i #[]).getD j 0

/-- The mean of several dials with the same amounts, such as the results against each deck of a field. Each dial counts the same. The dials must come from different seeds. Without a dial, with
different amounts or with an unknown noise the noise of the answer is unknown. -/
def mix (l : List Dial) : Dial :=
  match l with
  | [] => default
  | d :: _ =>
    let k : Rat := l.length
    let at_ := Array.range d.size
    {amounts := d.amounts,means := at_.map fun i => (l.map (·.mean i)).sum/k,
     noise := if l.all fun e => e.amounts == d.amounts && e.noise.size = d.size then at_.map fun i => at_.map fun j => (l.map (·.spread i j)).sum/(k*k) else #[]}

/-- Two amounts or more in rising order, with a result for each amount and a noise for each pair. -/
def complete : Bool := 2 ≤ d.size && (d.amounts.zip (d.amounts.drop 1)).all (fun (a,b) => a < b) && d.means.size = d.size && d.noise.size = d.size && d.noise.all (·.size = d.size)

/-- The amount at place `i` is better than the one at place `j` by more than `margin`, and `z` standard deviations do not explain it. -/
def beats (margin z : Rat) (i j : Nat) : Bool := let x := d.mean i - d.mean j - margin; 0 < x && z*z*d.spread i j < x*x
/-- The amount at place `j` is not better than the one at place `i` by more than `margin`, and `z` standard deviations do not change this. -/
def near (margin z : Rat) (i j : Nat) : Bool := let x := d.mean j - d.mean i - margin; x ≤ 0 && z*z*d.spread j i ≤ x*x
/-- No amount is better than this one by more than `margin`. -/
def good (margin z : Rat) (i : Nat) : Bool := (List.range d.size).all (d.near margin z i)
/-- Some amount is better than this one by more than `margin`. -/
def bad (margin z : Rat) (i : Nat) : Bool := (List.range d.size).any fun j => d.beats margin z j i

/-- The places of the list with the greatest mean, the first one of equal means. -/
def top (l : List Nat) : Option Nat := l.foldl (fun b i => match b with | none => some i | some b => if d.mean b < d.mean i then some i else some b) none
/-- The amount with the best mean. It can be a lucky one, so read `verdict` first. -/
def best : Option Int := (d.top (List.range d.size)).bind (d.amounts[·]?)
/-- Amounts that are not surely bad. The best amount is probably one of them. -/
def left (margin : Rat := 0) (z : Rat := 5/2) : List Int := d.amounts.zipIdx.filterMap fun (a,i) => if d.bad margin z i then none else some a

/-- Judge the choice. A difference of at most `margin` does not count, so choose the least difference that a player would care about. With noise and a margin of zero, an end can never be as good as
the others, and the answer is `inside` or `unsure`. `z` counts standard deviations. The search looks at each amount inside the range, so more amounts give more false answers: with five amounts and
the default, a choice without a best amount inside the range gives `inside` in fewer than one case in thirty. Do not repeat a test until it passes. -/
def verdict (margin : Rat) (z : Rat := 5/2) : Pull :=
  if !d.complete then .unsure else
  let last := d.size-1
  if (List.range d.size).all (d.good margin z) then .flat else
  match d.good margin z 0,d.good margin z last with
  | true,true => .either
  | true,false => .least
  | false,true => .most
  | false,false => match d.top ((List.range d.size).filter fun i => d.beats margin z i 0 && d.beats margin z i last) with
    | some i => .inside (d.amounts.getD i 0)
    | none => .unsure

/-- Judge one amount for all situations. Each dial holds the results of one situation. All dials need the same amounts. With one situation the answer is never `moves` for exact results, because the
best amount is good. -/
def shift (l : List Dial) (margin : Rat) (z : Rat := 5/2) : Shift :=
  match l with
  | [] => .unsure
  | d :: _ =>
    if !l.all (fun e => e.complete && e.amounts == d.amounts) then .unsure else
    let all := List.range d.size
    match all.find? fun i => l.all (·.good margin z i) with
    | some i => .same (d.amounts.getD i 0)
    | none => if all.all fun i => l.any (·.bad margin z i) then .moves else .unsure

/-! ## What the answers mean -/

theorem beats_mean {d : Dial} {margin z : Rat} {i j : Nat} (h : d.beats margin z i j = true) : d.mean j + margin < d.mean i := by
  simp only [beats,Bool.and_eq_true,decide_eq_true_eq] at h
  have := h.1
  grind

theorem near_mean {d : Dial} {margin z : Rat} {i j : Nat} (h : d.near margin z i j = true) : d.mean j ≤ d.mean i + margin := by
  simp only [near,Bool.and_eq_true,decide_eq_true_eq] at h
  have := h.1
  grind

private theorem top_mem {d : Dial} {l : List Nat} {i : Nat} (h : d.top l = some i) : i ∈ l := by
  have key : ∀ (l : List Nat) (b : Option Nat),
      l.foldl (fun b i => match b with | none => some i | some b => if d.mean b < d.mean i then some i else some b) b = some i → i ∈ l ∨ b = some i := by
    intro l
    induction l with
    | nil => intro b h; exact .inr h
    | cons a l ih =>
      intro b h
      rcases ih _ h with m | e
      · exact .inl (.tail _ m)
      · cases b with
        | none => cases e; exact .inl (.head _)
        | some b => simp only at e; split at e
                    · cases e; exact .inl (.head _)
                    · exact .inr e
  rcases key l none h with m | e
  · exact m
  · cases e

/-- An answer `inside` names an amount whose mean is better than the means of both ends by more than the margin. -/
theorem verdict_inside {d : Dial} {margin z : Rat} {a : Int} (h : d.verdict margin z = .inside a) :
    ∃ i < d.size, d.amounts.getD i 0 = a ∧ d.mean 0 + margin < d.mean i ∧ d.mean (d.size-1) + margin < d.mean i := by
  unfold verdict at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h <;> try cases h
  split at h
  · rename_i i e
    have m := List.mem_filter.mp (top_mem e)
    simp only [Bool.and_eq_true] at m
    exact ⟨i,List.mem_range.mp m.1,by cases h; rfl,beats_mean m.2.1,beats_mean m.2.2⟩
  · cases h

/-- After the answer `moves`, no amount is good enough in each situation. -/
theorem shift_moves {l : List Dial} {margin z : Rat} (h : shift l margin z = .moves) {i : Nat} (hi : ∀ d ∈ l, i < d.size) :
    ∃ d ∈ l, ∃ j < d.size, d.mean i + margin < d.mean j := by
  unfold shift at h
  split at h
  · cases h
  rename_i d rest
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i all
    obtain ⟨e,he,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr (hi d (.head _))))
    obtain ⟨j,hj,b⟩ := List.any_eq_true.mp b
    exact ⟨e,he,j,List.mem_range.mp hj,beats_mean b⟩
  · cases h

/-- After the answer `same`, the amount is good enough in each situation. -/
theorem shift_same {l : List Dial} {margin z : Rat} {a : Int} (h : shift l margin z = .same a) :
    ∃ i, (∀ d ∈ l, d.amounts.getD i 0 = a) ∧ ∀ d ∈ l, ∀ j < d.size, d.mean j ≤ d.mean i + margin := by
  unfold shift at h
  split at h
  · cases h
  rename_i d rest
  split at h
  · cases h
  rename_i full
  dsimp only at h
  split at h
  · rename_i i e
    have ok := List.find?_some e
    simp only [Bool.not_eq_true',Bool.not_eq_false,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at full
    refine ⟨i,fun x hx => ?_,fun x hx j hj => near_mean (List.all_eq_true.mp (List.all_eq_true.mp ok x hx) j (List.mem_range.mpr hj))⟩
    rw [(full x hx).2]; cases h; rfl
  · split at h <;> cases h

private theorem exact_spread (rows : List (Int × Rat)) (i j : Nat) : (exact rows).spread i j = 0 := by
  simp only [exact,spread,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> simp [Array.getElem?_replicate]
  split <;> rfl

private theorem exact_beats {rows : List (Int × Rat)} {margin z : Rat} {i j : Nat} (h : (exact rows).near margin z i j = false) :
    (exact rows).beats margin z j i = true := by
  simp only [near,beats,exact_spread,Rat.mul_zero] at *
  have sq : ∀ x : Rat, 0 ≤ x*x := fun x => by
    rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with p | p
    · exact Rat.mul_nonneg p p
    · have q : 0 ≤ -x := by grind
      have := Rat.mul_nonneg q q; grind
  simp only [sq,decide_true,Bool.and_true,decide_eq_false_iff_not,Rat.not_le] at h
  simp only [h,decide_true,Bool.true_and,decide_eq_true_eq]
  exact Rat.mul_pos h h

private theorem peak (f : Nat → Rat) : ∀ n, 0 < n → ∃ b < n, ∀ j < n, f j ≤ f b
  | 1,_ => ⟨0,by omega,fun j h => by have : j = 0 := by omega
                                     subst this; exact Rat.le_refl⟩
  | n+2,_ => by
    obtain ⟨b,hb,top⟩ := peak f (n+1) (by omega)
    rcases (Rat.le_total : f b ≤ f (n+1) ∨ f (n+1) ≤ f b) with p | p
    · refine ⟨n+1,by omega,fun j h => ?_⟩
      by_cases e : j = n+1
      · subst e; exact Rat.le_refl
      · exact Rat.le_trans (top j (by omega)) p
    · refine ⟨b,by omega,fun j h => ?_⟩
      by_cases e : j = n+1
      · subst e; exact p
      · exact top j (by omega)

private theorem beats_of_not_good {rows : List (Int × Rat)} {margin z : Rat} {i b : Nat} (h : (exact rows).good margin z i = false)
    (top : ∀ j < (exact rows).size, (exact rows).mean j ≤ (exact rows).mean b) : (exact rows).beats margin z b i = true := by
  simp only [good,List.all_eq_false,List.mem_range,Bool.not_eq_true] at h
  obtain ⟨j,hj,far⟩ := h
  have less := beats_mean (exact_beats far)
  cases e : (exact rows).near margin z i b with
  | false => exact exact_beats e
  | true => have a := near_mean e; have c := top j hj; grind

/-- Exact results always decide. So the answer `unsure` for a complete dial comes from noise only. -/
theorem exact_decides {rows : List (Int × Rat)} {margin z : Rat} (full : (exact rows).complete = true) : (exact rows).verdict margin z ≠ .unsure := by
  have two : 2 ≤ (exact rows).size := by simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at full; exact full.1.1.1.1
  obtain ⟨b,hb,top⟩ := peak (exact rows).mean _ (by omega : 0 < (exact rows).size)
  unfold verdict
  rw [full]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  split
  · simp
  split <;> try simp
  rename_i low high
  have mem : b ∈ (List.range (exact rows).size).filter fun i => (exact rows).beats margin z i 0 && (exact rows).beats margin z i ((exact rows).size-1) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hb,by simp [beats_of_not_good low top,beats_of_not_good high top]⟩
  split
  · simp
  · rename_i e
    exfalso
    have some_ : ∀ (l : List Nat) (b : Option Nat), (b.isSome ∨ l ≠ []) →
        (l.foldl (fun b i => match b with | none => some i | some b => if (exact rows).mean b < (exact rows).mean i then some i else some b) b).isSome := by
      intro l
      induction l with
      | nil => intro b h; rcases h with h | h
               · exact h
               · exact absurd rfl h
      | cons a l ih =>
        intro b _
        refine ih _ (.inl ?_)
        cases b with
        | none => rfl
        | some b => simp only; split <;> rfl
    have := some_ _ none (.inr (List.ne_nil_of_mem mem))
    unfold Dial.top at e
    rw [e] at this
    cases this
end Dial
end Gamelib.Lab
