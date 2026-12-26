import Gamelib.Verification.Balance.Stages

/-! Review a list of levels of any game: a puzzle, a campaign of battles or a series of courses. Find new things that come too fast or before their answer, win rates outside their target, hard
levels without a rest, levels in which skill does not count, and the effect of a limit of moves or time.

The functions need numbers and names only. A win rate comes from your simulation or from records of players, as pairs of won and played games. -/

namespace Gamelib.Lab

/-! ## New things -/
section Debuts
variable {K L : Type} [DecidableEq K]

/-- The things of each level that no earlier level had. `known` holds things that the player knows before the first level. -/
def debuts (levels : List (List K)) (known : List K := []) : List (List K) := match levels with
  | [] => []
  | l :: rest => (l.eraseDups.filter fun k => !known.contains k) :: debuts rest (known ++ l)

/-- Each thing of a level is known before, or it has its first appearance in this level or in an earlier one. -/
theorem debuts_cover {levels : List (List K)} {known : List K} {i : Nat} {l : List K} {k : K} (at_ : levels[i]? = some l) (mem : k ∈ l) :
    k ∈ known ∨ ∃ (j : Nat) (d : List K), j ≤ i ∧ (debuts levels known)[j]? = some d ∧ k ∈ d := by
  induction levels generalizing known i with
  | nil => simp at at_
  | cons x rest ih =>
    by_cases old : k ∈ known
    · exact .inl old
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
      subst at_
      exact .inr ⟨0,_,Nat.le_refl _,rfl,by simp [mem,old]⟩
    | succ i =>
      rcases ih (known := known ++ x) (i := i) (by simpa using at_) with h | ⟨j,d,le,row,md⟩
      · have here : k ∈ x := (List.mem_append.mp h).resolve_left old
        exact .inr ⟨0,_,Nat.zero_le _,rfl,by simp [here,old]⟩
      · exact .inr ⟨j+1,d,Nat.succ_le_succ le,by simpa [debuts] using row,md⟩

/-- Levels with more than `most` new things. Numbers count from zero. -/
def crowdedDebuts (levels : List (List K)) (most : Nat := 1) (known : List K := []) : List (Nat × List K) :=
  ((debuts levels known).zipIdx.filter fun (d,_) => most < d.length).map fun (d,i) => (i,d)

theorem crowdedDebuts_nil {levels : List (List K)} {most i : Nat} {known d : List K} (h : crowdedDebuts levels most known = [])
    (row : (debuts levels known)[i]? = some d) : d.length ≤ most := by
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) (d,i) (List.mem_zipIdx_iff_getElem?.mpr row)
  simpa using this

/-- Threats that appear before the player has an answer, with their level. `offers` lists what the player gets for each level, and `answers` whether an offer helps against a threat. `lead` is
the number of levels by which the answer must come earlier. With zero the same level is early enough. -/
def unanswered (threats : List (List K)) (offers : List (List L)) (answers : K → L → Bool) (lead : Nat := 0) : List (Nat × K) :=
  (debuts threats).zipIdx.flatMap fun (d,i) =>
    let owned := if i < lead then [] else (offers.take (i+1-lead)).flatten
    (d.filter fun k => !owned.any (answers k)).map (i,·)

theorem unanswered_nil {threats : List (List K)} {offers : List (List L)} {answers : K → L → Bool} {i : Nat} {d : List K} {k : K}
    (h : unanswered threats offers answers = []) (row : (debuts threats)[i]? = some d) (mem : k ∈ d) :
    ∃ o ∈ (offers.take (i+1)).flatten, answers k o = true := by
  have a := List.flatMap_eq_nil_iff.mp h (d,i) (List.mem_zipIdx_iff_getElem?.mpr row)
  have b := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp a) k mem
  simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,Bool.not_eq_true',Bool.not_eq_false,List.any_eq_true] at b
  exact b
end Debuts

/-! ## Win rates along the way -/

/-- Won and played games. -/
abbrev Score := Nat × Nat
def Score.rate (s : Score) : Rat := (s.1 : Rat)/max 1 s.2

/-- What the designer wants from a level. A `hard` level needs a rest after it. -/
structure Aimed where
  name : String
  band : Band
  hard : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Levels whose score is not clearly inside the target, with the rate and the answer. A level without a score is unsure. -/
def offTarget (levels : List Aimed) (scores : List Score) (z : Rat := 2) : List (String × Rat × Verdict) :=
  levels.zipIdx.filterMap fun (l,i) =>
    let s : Score := scores.getD i (0,0)
    let v := l.band.judge s.1 s.2 z
    if v == .inside then none else some (l.name,s.rate,v)

/-- Without an entry, the measured rate of each level lies in its target. -/
theorem offTarget_nil {levels : List Aimed} {scores : List Score} {z : Rat} (h : offTarget levels scores z = []) {i : Nat} {l : Aimed} (row : levels[i]? = some l) :
    l.band.judge (scores.getD i (0,0)).1 (scores.getD i (0,0)).2 z = .inside := by
  have := List.filterMap_eq_nil_iff.mp h (l,i) (List.mem_zipIdx_iff_getElem?.mpr row)
  simpa using this

/-- Hard levels whose next level is not easier by at least `rise`. The last level needs no rest. -/
def restless (levels : List Aimed) (rates : List Rat) (rise : Rat) : List (String × String) :=
  ((levels.zip rates).zip (levels.zip rates).tail).filterMap fun ((a,x),(b,y)) => if a.hard && y < x+rise then some (a.name,b.name) else none

theorem restless_nil {levels : List Aimed} {rates : List Rat} {rise : Rat} (h : restless levels rates rise = []) {a b : Aimed} {x y : Rat}
    (next : ((a,x),(b,y)) ∈ (levels.zip rates).zip (levels.zip rates).tail) (hard : a.hard = true) : x+rise ≤ y := by
  have := List.filterMap_eq_nil_iff.mp h _ next
  simp only [hard,Bool.true_and,decide_eq_true_eq,ite_eq_right_iff,reduceCtorEq,imp_false] at this
  exact Rat.not_lt.mp this

/-- Levels at which a better player gains less than `least` over a weaker one. -/
def unskilled (names : List String) (weak strong : List Rat) (least : Rat) : List (String × Rat) :=
  (names.zip (weak.zip strong)).filterMap fun (n,a,b) => if b-a < least then some (n,b-a) else none

/-- The mean of a list, or zero for an empty one. -/
def average (l : List Rat) : Rat := l.sum/max 1 l.length

/-- The part of the results of one level that the player does not explain. `rates` holds the rate of each player model, and each model plays equally often. Give a win the value 1 and a loss the value 0: this
is the mean spread inside one model divided by the whole spread. It is one if all models win equally often, and also if all always win or always lose. -/
def luckPart (rates : List Rat) : Rat :=
  let m := average rates
  if m*(1-m) = 0 then 1 else average (rates.map fun p => p*(1-p))/(m*(1-m))

/-! ## A limit of moves, turns or time

Play each game without a limit and record what is missing. Then one set of games gives the rate for every limit. This is only right if the player does not look at the limit. -/

/-- The number of moves to the goal. `left` holds what is missing at the start and after each move. The game stops at zero, or when the simulation gives up. -/
def need? (left : Array Nat) : Option Nat := left.findIdx? (· == 0)
/-- The goal is reached with this limit. The last move counts in full. -/
def winsIn (limit : Nat) (left : Array Nat) : Bool := (need? left).any (· ≤ limit)
/-- Wins and games for a limit. -/
def scoreIn (limit : Nat) (games : List (Array Nat)) : Score := (games.countP (winsIn limit),games.length)
def rateIn (limit : Nat) (games : List (Array Nat)) : Rat := (scoreIn limit games).rate

theorem winsIn_mono {a b : Nat} (le : a ≤ b) {left : Array Nat} (h : winsIn a left = true) : winsIn b left = true := by
  unfold winsIn at *
  cases e : need? left with
  | none => simp [e] at h
  | some n => simp only [e,Option.any_some,decide_eq_true_eq] at h ⊢; omega

/-- A greater limit never loses a win. -/
theorem scoreIn_mono {a b : Nat} (le : a ≤ b) (games : List (Array Nat)) : (scoreIn a games).1 ≤ (scoreIn b games).1 :=
  List.countP_mono_left fun _ _ h => winsIn_mono le h

/-- The least limit with at least the rate `target`, up to `most`. -/
def limitFor (target : Rat) (games : List (Array Nat)) (most : Nat) : Option Nat := (List.range (most+1)).find? fun n => target ≤ rateIn n games

/-- The rate with `step` fewer moves, with the limit and with `step` more moves. -/
def around (limit step : Nat) (games : List (Array Nat)) : Rat × Rat × Rat := (rateIn (limit-step) games,rateIn limit games,rateIn (limit+step) games)

/-- The share of the lost games in which at most `near` items are missing at the end. Without a loss it is zero. -/
def nearLosses (limit near : Nat) (games : List (Array Nat)) : Rat :=
  let lost := games.filter fun g => !winsIn limit g
  (lost.countP fun g => g.getD (min limit (g.size-1)) 0 ≤ near : Nat)/(max 1 lost.length : Nat)

end Gamelib.Lab
