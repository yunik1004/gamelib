import Gamelib.Core.Probability.Rates
import Std.Data.HashMap

/-! Exact chances for long chains of random steps. `Distribution.bind` multiplies the ticket totals of all rows, so a chain with many states and different totals makes
huge numbers. `Chances` keeps one reduced fraction for each state. The sum of one is part of the type, so no step can lose a case. -/

namespace Gamelib

/-- The sum of `score a * p` over all rows. -/
def Chances.weigh {A : Type} (rows : List (A × Rat)) (score : A → Rat) : Rat := (rows.map fun r => score r.1 * r.2).sum

/-- Outcomes with their chances. The chances have the sum one. An outcome can have more than one row. -/
structure Chances (A : Type) where
  rows : Array (A × Rat)
  total : Chances.weigh rows.toList (fun _ => 1) = 1

namespace Chances
variable {A B : Type}

/-- The mean of a score. -/
def mean (c : Chances A) (score : A → Rat) : Rat := weigh c.rows.toList score
/-- The chance of an event. -/
def chance (c : Chances A) (event : A → Bool) : Rat := c.mean fun a => if event a then 1 else 0

def certain (a : A) : Chances A := ⟨#[(a,1)],by simp [weigh,Rat.add_zero]⟩

private theorem weigh_cons (x : A × Rat) (xs : List (A × Rat)) (score : A → Rat) : weigh (x :: xs) score = score x.1 * x.2 + weigh xs score := by
  simp [weigh]

private theorem weigh_set (l : List (A × Rat)) (i : Nat) (a : A) (p q : Rat) (score : A → Rat) (h : l[i]? = some (a,p)) :
    weigh (l.set i (a,p+q)) score = weigh l score + score a * q := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp at h; subst h; simp only [List.set_cons_zero,weigh_cons]; grind
    | succ i => simp only [List.set_cons_succ,weigh_cons,ih i (by simpa using h)]; grind

/-- Add a chance to the row that the index names, if that row really holds the outcome. Otherwise add a new row. A wrong index can only cost a second row. -/
private def add [DecidableEq A] (rows : Array (A × Rat)) (i : Nat) (a : A) (q : Rat) : Array (A × Rat) :=
  match rows[i]? with
  | some (b,p) => if b = a then rows.setIfInBounds i (b,p+q) else rows.push (a,q)
  | none => rows.push (a,q)

private theorem weigh_add [DecidableEq A] (rows : Array (A × Rat)) (i : Nat) (a : A) (q : Rat) (score : A → Rat) :
    weigh (add rows i a q).toList score = weigh rows.toList score + score a * q := by
  unfold add
  split
  · rename_i b p h
    split
    · rename_i e; subst e
      rw [Array.toList_setIfInBounds]
      exact weigh_set _ _ _ _ _ _ (by simpa using h)
    · simp [weigh,Rat.add_zero]
  · simp [weigh,Rat.add_zero]

private abbrev Table (A : Type) [BEq A] [Hashable A] := Array (A × Rat) × Std.HashMap A Nat

private def put [DecidableEq A] [Hashable A] (t : Table A) (a : A) (q : Rat) : Table A :=
  match t.2[a]? with
  | some i => (add t.1 i a q,t.2)
  | none => (add t.1 t.1.size a q,t.2.insert a t.1.size)

private theorem weigh_put [DecidableEq A] [Hashable A] (t : Table A) (a : A) (q : Rat) (score : A → Rat) :
    weigh (put t a q).1.toList score = weigh t.1.toList score + score a * q := by
  unfold put; split <;> exact weigh_add ..

private def gather [DecidableEq A] [Hashable A] (l : List (A × Rat)) (t : Table A) : Table A := l.foldl (fun t r => put t r.1 r.2) t

private theorem weigh_gather [DecidableEq A] [Hashable A] (l : List (A × Rat)) (t : Table A) (score : A → Rat) :
    weigh (gather l t).1.toList score = weigh t.1.toList score + weigh l score := by
  induction l generalizing t with
  | nil => simp [gather,weigh,Rat.add_zero]
  | cons x l ih => simp only [gather,List.foldl_cons] at ih ⊢; rw [ih,weigh_put,weigh_cons]; grind

/-- The chances of the rows of a ticket table. -/
private def share (d : Distribution B) (p : Rat) : List (B × Rat) :=
  let part := p/((d.entries.map Prod.snd).sum : Nat)
  d.entries.map fun (b,n) => (b,(n : Rat)*part)

private theorem weigh_share (d : Distribution B) (p : Rat) (score : B → Rat) : weigh (share d p) score = d.expectation score * p := by
  simp only [share,weigh,List.map_map,Function.comp_def,Distribution.expectation]
  generalize ((d.entries.map Prod.snd).sum : Rat) = n
  induction d.entries with
  | nil => simp [Rat.div_def,Rat.zero_mul]
  | cons x l ih => simp only [List.map_cons,List.sum_cons,Rat.div_def] at ih ⊢; grind

private def spread [DecidableEq B] [Hashable B] (l : List (A × Rat)) (f : A → Distribution B) (t : Table B) : Table B :=
  l.foldl (fun t r => gather (share (f r.1) r.2) t) t

private theorem weigh_spread [DecidableEq B] [Hashable B] (l : List (A × Rat)) (f : A → Distribution B) (t : Table B) (score : B → Rat) :
    weigh (spread l f t).1.toList score = weigh t.1.toList score + weigh l (fun a => (f a).expectation score) := by
  induction l generalizing t with
  | nil => simp [spread,weigh,Rat.add_zero]
  | cons x l ih => simp only [spread,List.foldl_cons] at ih ⊢; rw [ih,weigh_gather,weigh_share,weigh_cons]; grind

private theorem weigh_step [DecidableEq B] [Hashable B] (l : List (A × Rat)) (f : A → Distribution B) (score : B → Rat) :
    weigh (spread l f (#[],∅)).1.toList score = weigh l (fun a => (f a).expectation score) := by
  rw [weigh_spread]; simp [weigh,Rat.zero_add]

/-- One random step from each outcome. Equal results share one row. -/
def step [DecidableEq B] [Hashable B] (c : Chances A) (f : A → Distribution B) : Chances B :=
  ⟨(spread c.rows.toList f (#[],∅)).1,by rw [weigh_step]; simpa only [Distribution.expectation_const] using c.total⟩

/-- The mean after a step is the mean of the means. So a chain of steps gives the exact numbers of the whole process. -/
theorem mean_step [DecidableEq B] [Hashable B] (c : Chances A) (f : A → Distribution B) (score : B → Rat) :
    (c.step f).mean score = c.mean fun a => (f a).expectation score := weigh_step ..

theorem chance_step [DecidableEq B] [Hashable B] (c : Chances A) (f : A → Distribution B) (event : B → Bool) :
    (c.step f).chance event = c.mean fun a => (f a).probability event := mean_step ..

/-- Change the outcomes and put equal results together. -/
def map [DecidableEq B] [Hashable B] (c : Chances A) (f : A → B) : Chances B := c.step fun a => .certain (f a)

theorem mean_map [DecidableEq B] [Hashable B] (c : Chances A) (f : A → B) (score : B → Rat) : (c.map f).mean score = c.mean fun a => score (f a) := by
  simp only [map,mean_step,Distribution.expectation_certain]

def ofDistribution [DecidableEq A] [Hashable A] (d : Distribution A) : Chances A := (certain ()).step fun _ => d

theorem mean_ofDistribution [DecidableEq A] [Hashable A] (d : Distribution A) (score : A → Rat) : (ofDistribution d).mean score = d.expectation score := by
  rw [ofDistribution,mean_step]; simp [mean,certain,weigh,Rat.add_zero]

/-- Repeat a step. The step receives the number of the repetition, counted from zero. -/
def chain [DecidableEq A] [Hashable A] (c : Chances A) (f : Nat → A → Distribution A) (count : Nat) : Chances A :=
  (List.range count).foldl (fun c k => c.step (f k)) c

/-- The mean square distance from the mean. -/
def variance (c : Chances A) (score : A → Rat) : Rat := let m := c.mean score; c.mean fun a => (score a - m)*(score a - m)

private theorem weigh_event (l : List (A × Rat)) (event : A → Bool) :
    weigh l (fun a => if event a then 1 else 0) + weigh l (fun a => if !event a then 1 else 0) = weigh l fun _ => 1 := by
  induction l with
  | nil => simp [weigh,Rat.add_zero]
  | cons x l ih => simp only [weigh_cons]; cases event x.1 <;> simp <;> grind

/-- An event and its opposite have the sum one. -/
theorem chance_not (c : Chances A) (event : A → Bool) : c.chance event + c.chance (fun a => !event a) = 1 :=
  (weigh_event _ event).trans c.total

end Gamelib.Chances
