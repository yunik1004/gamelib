import Init.Data.Rat.Lemmas

/-! Check the balance of a whole game with a simulation that you supply. Play the same seeds before and after a change, compare
win rates with a target, and find choices, combinations and parameters that break the game. All results are exact and
repeat with the same seeds. The simulation must call the same rules as the design. -/

namespace Gamelib.Lab

/-! ## Random numbers -/

/-- A repeatable source of random numbers. -/
structure Dice where
  state : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- Mix all bits of a number (the finish of SplitMix64). -/
def scramble (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Dice for one seed. The seed is mixed first. Without this, the dice of a seed would repeat the dice of the seed before it one
roll later, and the runs of a trial would depend on each other. -/
def Dice.ofSeed (seed : Nat) : Dice := ⟨scramble (scramble (.ofNat seed + 0x1234567) + 0x632BE59BD9B4E019)⟩

/-- A number below `sides` and the next dice. The result is zero if `sides` is zero. -/
def Dice.roll (d : Dice) (sides : Nat) : Nat × Dice :=
  let s := d.state + 0x9E3779B97F4A7C15
  (if sides = 0 then 0 else (scramble s >>> 11).toNat % sides,⟨s⟩)

/-- True in `percent` of 100 cases. -/
def Dice.chance (d : Dice) (percent : Nat) : Bool × Dice := let (n,d) := d.roll 100; (n < percent,d)

/-! ## Win rates -/

/-- The results of one policy on a list of seeds. -/
structure Trial where
  wins : Array Bool
  deriving Repr, DecidableEq, Inhabited

/-- Play the seeds from `first` on. Compare two versions on the same seeds. After a search, test the result on seeds that the
search did not use. -/
def trial (runs : Nat) (play : Dice → Bool) (first : Nat := 0) : Trial := ⟨(Array.range runs).map fun k => play (.ofSeed (first+k))⟩

namespace Trial
def runs (t : Trial) : Nat := t.wins.size
def won (t : Trial) : Nat := t.wins.countP id
/-- The share of wins, or zero without a run. -/
def rate (t : Trial) : Rat := (t.won : Rat)/t.runs

/-- Positions of runs that change from a win to a loss, and of runs that change from a loss to a win. Add `first` to get the seed. Replay them to see the effect
of a change. -/
def flips (before after : Trial) : List Nat × List Nat :=
  let seeds := List.range (min before.runs after.runs)
  (seeds.filter fun k => before.wins.getD k false && !after.wins.getD k false,
    seeds.filter fun k => !before.wins.getD k false && after.wins.getD k false)
end Trial

/-- A target for a rate. Both ends belong to it. -/
structure Band where
  low : Rat
  high : Rat
  deriving Repr, DecidableEq, Inhabited

inductive Verdict where
  | inside
  | below
  | above
  /-- The runs do not separate the rate from an end of the target. Play more seeds or choose a wider target. -/
  | unsure
  deriving Repr, DecidableEq

/-- The sample lies more than `z` standard deviations away from the rate `p`. -/
def apart (won runs : Nat) (p : Rat) (z : Rat := 2) : Bool :=
  let d := won - runs*p
  z*z*runs*(p*(1-p)) < d*d

/-- Compare a sample with a target. `z` counts standard deviations. With two of them, about one test in twenty gives a wrong
answer at the end of the target, so do not repeat a test until it passes. -/
def Band.judge (b : Band) (won runs : Nat) (z : Rat := 2) : Verdict :=
  if runs = 0 then .unsure
  else if (won : Rat) < runs*b.low ∧ apart won runs b.low z then .below
  else if runs*b.high < (won : Rat) ∧ apart won runs b.high z then .above
  else if (b.low ≤ 0 ∨ (runs*b.low < won ∧ apart won runs b.low z)) ∧ (1 ≤ b.high ∨ ((won : Rat) < runs*b.high ∧ apart won runs b.high z)) then .inside
  else .unsure

/-- An answer `inside` puts the measured rate inside the target. -/
theorem Band.judge_inside (b : Band) {won runs : Nat} {z : Rat} (h : b.judge won runs z = .inside) :
    (b.low ≤ 0 ∨ (runs*b.low < won)) ∧ (1 ≤ b.high ∨ (won : Rat) < runs*b.high) := by
  unfold judge at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i ok
    exact ⟨ok.1.imp id (·.1),ok.2.imp id (·.1)⟩
  · cases h

/-! ## Choices -/

variable {A B P : Type}

/-- Choices that lose by more than `margin` to one other choice in every situation. A player has no reason to take them. -/
def dead [DecidableEq A] (choices : List A) (cases_ : List B) (value : A → B → Rat) (margin : Rat := 0) : List (A × A) :=
  choices.filterMap fun a => (choices.find? fun b => a ≠ b && !cases_.isEmpty && cases_.all fun c => value a c + margin < value b c).map (a,·)

/-- Pairs of a choice and a situation in which the choice is worse than `basis` by more than `margin`. Use the rate of a player who
chooses by chance as the basis. `dead` misses a choice that fails for only one hero. This check finds it. -/
def trap (choices : List A) (cases_ : List B) (value : A → B → Rat) (basis : B → Rat) (margin : Rat := 0) : List (A × B) :=
  choices.flatMap fun a => (cases_.filter fun c => value a c + margin < basis c).map (a,·)

theorem trap_nil {choices : List A} {cases_ : List B} {value : A → B → Rat} {basis : B → Rat} {margin : Rat}
    (h : trap choices cases_ value basis margin = []) {a : A} {c : B} (ha : a ∈ choices) (hc : c ∈ cases_) :
    basis c ≤ value a c + margin := by
  have := List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha)
  have := List.filter_eq_nil_iff.mp this c hc
  exact Rat.not_lt.mp (by simpa using this)

/-- Choices that are the best by more than `margin` in every situation. Then the choice is no decision. -/
def dominant [DecidableEq A] (choices : List A) (cases_ : List B) (value : A → B → Rat) (margin : Rat := 0) : List A :=
  if cases_.isEmpty || choices.length < 2 then [] else
  choices.filter fun a => choices.all fun b => a = b || cases_.all fun c => value b c + margin < value a c

theorem dominant_sound [DecidableEq A] {choices : List A} {cases_ : List B} {value : A → B → Rat} {margin : Rat} {a b : A} {c : B}
    (h : a ∈ dominant choices cases_ value margin) (hb : b ∈ choices) (other : a ≠ b) (hc : c ∈ cases_) :
    value b c + margin < value a c := by
  unfold dominant at h
  split at h
  · cases h
  · have := List.all_eq_true.mp (List.mem_filter.mp h).2 b hb
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (this.resolve_left other) c hc)

/-- All lists of two to `size` different items, in the order of the input. -/
def groups (items : List A) (size : Nat := 3) : List (List A) :=
  (items.foldr (fun a out => out ++ (out.filter (·.length < size)).map (a :: ·)) [[]]).filter (2 ≤ ·.length)

/-- Combinations that are worth much more than their parts. `gain` is the advantage of a set over no item. A set is listed if its gain
is at least `factor` times the sum of the single gains and more than `margin` above the best smaller part of it. -/
def combos (items : List A) (gain : List A → Rat) (size : Nat := 3) (factor : Rat := 3/2) (margin : Rat := 1/20) : List (List A × Rat) :=
  (groups items size).filterMap fun g =>
    let sum := (g.map fun a => max 0 (gain [a])).sum
    let part := (g.mapIdx fun i _ => gain (g.eraseIdx i)).foldl max 0
    let all := gain g
    if 0 < all ∧ factor*sum ≤ all ∧ part + margin < all then some (g,all) else none

/-! ## Parameters -/

/-- A whole number of the design that may change between `low` and `high`. -/
structure Knob (P : Type) where
  name : String
  get : P → Int
  set : P → Int → P
  low : Int
  high : Int

/-- The design as it is, each knob at its two ends, and all knobs at their low and at their high ends. -/
def corners (knobs : List (Knob P)) (p : P) : List (String × P) :=
  ("design",p) :: (knobs.flatMap fun k => [(k.name ++ " low",k.set p k.low),(k.name ++ " high",k.set p k.high)]) ++
    [("all low",knobs.foldl (fun p k => k.set p k.low) p),("all high",knobs.foldl (fun p k => k.set p k.high) p)]

/-- Corners that break a rule, for example a fight without an end or a price of zero. An empty list of knobs tests no corner, so
the answer names it. -/
def stress (knobs : List (Knob P)) (p : P) (ok : P → Bool) : List String :=
  if knobs.isEmpty then ["no knobs"] else ((corners knobs p).filter fun c => !ok c.2).map (·.1)

theorem stress_nil {knobs : List (Knob P)} {p : P} {ok : P → Bool} (h : stress knobs p ok = []) {name : String} {q : P}
    (mem : (name,q) ∈ corners knobs p) : ok q = true := by
  unfold stress at h
  split at h
  · cases h
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) _ mem
  simpa using this

/-- A value outside the range of its knob. -/
def outside (knobs : List (Knob P)) (p : P) : List String :=
  (knobs.filter fun k => !(k.low ≤ k.get p && k.get p ≤ k.high)).map (·.name)

/-- How much a small step of each knob moves a measure. A step is `percent` of the value and at least one. Values stay in their range. -/
def sway (knobs : List (Knob P)) (p : P) (measure : P → Rat) (percent : Nat := 5) : List (String × Rat) :=
  let base := measure p
  knobs.map fun k =>
    let step := max 1 ((k.get p).natAbs*percent/100 : Nat)
    let shift (v : Int) := (measure (k.set p (max k.low (min k.high v))) - base).abs
    (k.name,max (shift (k.get p - step)) (shift (k.get p + step)))

/-- Knobs whose small step moves the measure by more than `limit`. A designer must handle them with care. -/
def brittle (knobs : List (Knob P)) (p : P) (measure : P → Rat) (limit : Rat) (percent : Nat := 5) : List String :=
  ((sway knobs p measure percent).filter (limit < ·.2)).map (·.1)

/-- Try up to `count+1` values across the range of a knob and take the first one whose measure is the nearest to `target`.
The measure need not rise or fall steadily. -/
def Knob.fit (k : Knob P) (p : P) (measure : P → Rat) (target : Rat) (count : Nat := 10) : Int × Rat :=
  let width := (k.high - k.low).toNat
  let values := ((List.range (count+1)).map fun i => k.low + ((width*i/(max 1 count) : Nat) : Int)).eraseDups
  values.foldl (init := (k.get p,measure p)) fun best v =>
    let m := measure (k.set p v)
    if (m - target).abs < (best.2 - target).abs then (v,m) else best

/-- The distance of a rate from a target band. -/
def Band.miss (b : Band) (x : Rat) : Rat := max 0 (max (b.low - x) (x - b.high))

/-- Change one to three knobs by chance. Large steps of up to half the range and small steps of one are mixed, so a search can leave
a bad region and still settle on a value. -/
def mutate (knobs : List (Knob P)) (p : P) (dice : Dice) : P × Dice := Id.run do
  let (count,d) := dice.roll 3
  let mut p := p
  let mut d := d
  for _ in [0:count+1] do
    let (i,d') := d.roll knobs.length
    d := d'
    if let some k := knobs[i]? then
      let (fine,d') := d.roll 6
      let most := max 1 ((k.high - k.low).toNat/2^(fine+1))
      let (step,d') := d'.roll (2*most+1)
      d := d'
      p := k.set p (max k.low (min k.high (k.get p + (step - most : Int))))
  return (p,d)

/-- Take a candidate only if it is better. -/
def better (best : P × Rat) (next : P × Rat) : P × Rat := if next.2 < best.2 then next else best

/-- Search for values of many knobs with a small `loss`, such as the sum of `Band.miss` over all targets. Each round tries `brood`
changes of the best design in parallel. The search can stop at a design that is only good in its surroundings, and a design that fits
the seeds of the loss can fail on others. So test the result with new seeds. -/
def tune (knobs : List (Knob P)) (p : P) (loss : P → Rat) (rounds brood : Nat) (dice : Dice := .ofSeed 0) : P × Rat :=
  ((List.range rounds).foldl (init := ((p,loss p),dice)) fun (best,dice) _ =>
    let (next,dice) := (List.range brood).foldl (init := (([] : List P),dice)) fun (out,d) _ =>
      let (q,d) := mutate knobs best.1 d
      (q :: out,d)
    let results := (next.map fun q => Task.spawn fun _ => (q,loss q)).map Task.get
    (results.foldl better best,dice)).1

private theorem better_le (best next : P × Rat) : (better best next).2 ≤ best.2 := by
  unfold better; split
  · exact Rat.le_of_lt ‹_›
  · exact Rat.le_refl

private theorem foldl_better_le (l : List (P × Rat)) (best : P × Rat) : (l.foldl better best).2 ≤ best.2 := by
  induction l generalizing best with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Rat.le_trans (ih _) (better_le ..)

/-- The search never makes the design worse. -/
theorem tune_le (knobs : List (Knob P)) (p : P) (loss : P → Rat) (rounds brood : Nat) (dice : Dice) :
    (tune knobs p loss rounds brood dice).2 ≤ loss p := by
  unfold tune
  generalize hs : ((p,loss p),dice) = s
  have start : s.1.2 ≤ loss p := by subst hs; exact Rat.le_refl
  clear hs
  generalize List.range rounds = l
  induction l generalizing s with
  | nil => exact start
  | cons a l ih => exact ih _ (Rat.le_trans (foldl_better_le ..) start)

/-! ## Money over time -/

inductive Trouble where
  /-- The stock grows to `factor` times its start and still grows in the last quarter. -/
  | inflation
  /-- The stock stays at or below the `floor` for `streak` steps. -/
  | starvation (from_ : Nat)
  /-- The more a player owns, the more the player gains. -/
  | snowball
  deriving Repr, DecidableEq

/-- Limits for a history of a stock, such as the gold after each stage. -/
structure Health where
  factor : Rat := 4
  /-- A start below this number counts as this number. -/
  least : Rat := 10
  floor : Rat := 0
  streak : Nat := 3
  /-- The least correlation between the stock and its next gain. -/
  link : Rat := 4/5
  deriving Repr, DecidableEq

/-- The correlation of two lists is at least `link`. The test compares squares, so it stays exact. -/
def linked (xs ys : List Rat) (link : Rat) : Bool :=
  let n : Rat := (xs.zip ys).length
  let mean (l : List Rat) := l.sum/n
  let dx := xs.map (· - mean xs)
  let dy := ys.map (· - mean ys)
  let cov := (List.zipWith (·*·) dx dy).sum
  let size := (dx.map fun d => d*d).sum * (dy.map fun d => d*d).sum
  0 < size && 0 < cov && link*link*size ≤ cov*cov

/-- Find trouble in one history. Four steps are too few for inflation and for a snowball. -/
def Health.check (h : Health) (stock : List Rat) : List Trouble :=
  let gains := List.zipWith (fun a b => b - a) stock (stock.drop 1)
  let first := max h.least ((stock.head?).getD 0)
  let last := (stock.getLast?).getD 0
  let late := stock.getD (stock.length - 1 - stock.length/4) 0
  let dry := (List.range (stock.length + 1 - h.streak)).find? fun i => ((stock.drop i).take h.streak).all (· ≤ h.floor)
  (if 4 < stock.length && h.factor*first ≤ last && late < last then [.inflation] else []) ++
  (match dry with | some i => if 0 < h.streak && !stock.isEmpty then [.starvation i] else [] | none => []) ++
  if 4 < stock.length && linked (stock.dropLast) gains h.link then [.snowball] else []

/-! ## Comparison of two versions -/

/-- A saved result of a version. `slack` is the change that needs no attention. -/
structure Mark where
  name : String
  value : Rat
  slack : Rat := 0
  deriving Repr, DecidableEq

/-- Results that differ from the marks, with the old and the new value. A result that moved by more than its slack has both values. A mark without
a result has no new value. A result without a mark has no old value, so a new hero or item cannot enter without a review.
Update the marks only after a review of these changes. -/
def moved (marks : List Mark) (now : List (String × Rat)) : List (String × Option Rat × Option Rat) :=
  (marks.filterMap fun m => match now.lookup m.name with
    | some v => if m.slack < (v - m.value).abs then some (m.name,some m.value,some v) else none
    | none => some (m.name,some m.value,none)) ++
  now.filterMap fun (name,v) => if marks.any (·.name == name) then none else some (name,none,some v)

/-- Without a listed change, each result has a mark. -/
theorem moved_nil {marks : List Mark} {now : List (String × Rat)} (h : moved marks now = []) {name : String} {v : Rat}
    (mem : (name,v) ∈ now) : marks.any (·.name == name) = true := by
  have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 _ mem
  simpa using this

/-! ## Comparison with real players -/

/-- The share of pairs of items that a prediction puts in the same order as the record. Each entry holds a predicted and a recorded
number. Pairs with equal records do not count, and an equal prediction counts as half. A prediction by chance gets one half.
The answer is `none` without a pair to compare. -/
def agree (l : List (Rat × Rat)) : Option Rat :=
  let pairs := (l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).map (a,·)).filter fun (a,b) => a.2 != b.2
  if pairs.isEmpty then none else
    some ((pairs.map fun (a,b) => if a.1 = b.1 then (1/2 : Rat) else if (a.1 < b.1) = (a.2 < b.2) then 1 else 0).sum/pairs.length)

/-- The mean distance between prediction and record, or zero without an entry. -/
def drift (l : List (Rat × Rat)) : Rat := (l.map fun (a,b) => (a-b).abs).sum/l.length

end Gamelib.Lab
