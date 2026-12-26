import Gamelib.Verification.Balance.Audit

/-! Compare characters, start places or items after rounds of everybody against everybody. A round with eight players gives 28 pairs, so few rounds
already compare two characters. Use the rates with `Lab.lopsided`, `Lab.uncountered` and `Lab.dominant`. -/

namespace Gamelib.Lab
variable {A : Type}

/-- The result of one round: the label of each player and the number of players who did better. Zero is the first place. Equal numbers are ties. -/
abbrev Table (A : Type) := List (A × Nat)

variable [DecidableEq A]

/-- Pairs of a player `a` and another player `b` of the same round: the pairs in which `a` did better, those with a tie, and all pairs. -/
def duels (l : List (Table A)) (a b : A) : Nat × Nat × Nat :=
  l.foldl (init := (0,0,0)) fun s row =>
    (row.zipIdx.filter (·.1.1 = a)).foldl (init := s) fun s (x,i) =>
      (row.zipIdx.filter fun (y,j) => y.1 = b && i != j).foldl (init := s) fun (won,ties,all) (y,_) =>
        (if x.2 < y.2 then won+1 else won,if x.2 = y.2 then ties+1 else ties,all+1)

/-- The chance that `a` does better than `b` in the same round. A tie counts one half. Without a pair the answer is one half, so look at `unmet` too. -/
def outlast (l : List (Table A)) (a b : A) : Rat :=
  let (won,ties,all) := duels l a b
  if all = 0 then 1/2 else ((2*won + ties : Nat) : Rat)/(2*all : Nat)

/-- Pairs of labels with fewer than `least` common rounds. `outlast` says little about them. -/
def unmet (l : List (Table A)) (labels : List A) (least : Nat := 100) : List (A × A) :=
  labels.zipIdx.flatMap fun (a,i) => (labels.drop (i+1)).filterMap fun b => if (duels l a b).2.2 < least then some (a,b) else none

/-- The first places of a label without a tie, and its entries. -/
def firsts (l : List (Table A)) (a : A) : Nat × Nat :=
  l.foldl (init := (0,0)) fun s row =>
    let alone := row.countP (·.2 = 0) = 1
    row.foldl (init := s) fun (won,all) (b,n) => if b = a then (if n = 0 && alone then won+1 else won,all+1) else (won,all)

/-- Labels whose share of first places is not surely inside the band, with the answer of `Band.judge`. In a fair round of `n` players the share is near `1/n`. -/
def uneven (l : List (Table A)) (labels : List A) (band : Band) (z : Rat := 2) : List (A × Verdict) :=
  labels.filterMap fun a =>
    let (won,all) := firsts l a
    match band.judge won all z with | .inside => none | v => some (a,v)

/-- Without an entry, each listed label wins inside the band. -/
theorem uneven_nil {l : List (Table A)} {labels : List A} {band : Band} {z : Rat} (h : uneven l labels band z = []) {a : A} (ha : a ∈ labels) :
    band.judge (firsts l a).1 (firsts l a).2 z = .inside := by
  have := List.filterMap_eq_nil_iff.mp h a ha
  split at this
  rename_i won all eq
  rw [eq]
  split at this
  · assumption
  · cases this

/-- The mean place of a label, or `none` without an entry. -/
def meanPlace (l : List (Table A)) (a : A) : Option Rat :=
  let places := l.flatMap fun row => (row.filter (·.1 = a)).map (·.2)
  if places.isEmpty then none else some ((places.sum : Nat)/(places.length : Rat))

end Gamelib.Lab
