import Gamelib.Core.Spawn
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

/-- A list with only this value. The compiler does not look through this function, so it cannot move the work for `a` into a task. Give it all values that a task reads. -/
@[noinline] def held {A : Type} (a : A) : List A := [a]

/-- `sweep` that leaves out the rest of the work if nobody needs the answer any more, see `Gamelib.stopped`. -/
@[inline] unsafe def sweepUnsafe {A : Type} (count : Nat) (f : Nat → A) (tasks : Nat := 8) : List A := match held (count,f,tasks) with
  | [] => []
  | (count,f,tasks) :: _ =>
    let tasks := max 1 tasks
    let size := max 1 ((count + tasks - 1)/tasks)
    ((List.range ((count + size - 1)/size)).map fun k => spawn fun _ => ((List.range size).map (k*size + ·)).filterMap fun i =>
      if i < count && !unsafeBaseIO (stopped i) then some (f i) else none).flatMap Task.get

/-- The results of `f` for all numbers below `count`, in their order. At most `tasks` workers share the work, eight without another number. `sweep_eq` proves that the number of workers does not
change the results. A sweep inside another one multiplies the workers. The interpreter evaluates a definition without arguments of the same file again in each worker that reads it.
So write a function that receives a large value as an argument and calls `sweep`. The function is inline, so each worker keeps its values from game to game. A compiled function that receives `f` and
calls `sweep` loses them after each game, unless it is inline too. Only a caller that has thrown the answer away gets a shorter list, see `Gamelib.stopped`. -/
@[inline, implemented_by sweepUnsafe] def sweep {A : Type} (count : Nat) (f : Nat → A) (tasks : Nat := 8) : List A :=
  let tasks := max 1 tasks
  let size := max 1 ((count + tasks - 1)/tasks)
  ((List.range ((count + size - 1)/size)).map fun k => spawn fun _ => ((List.range size).map (k*size + ·)).filterMap fun i => if i < count then some (f i) else none).flatMap Task.get

private theorem blocks (size n : Nat) : (List.range n).flatMap (fun k => (List.range size).map (k*size + ·)) = List.range (n*size) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul,List.range_add]; simp

private theorem cut {A : Type} (count more : Nat) (f : Nat → A) :
    ((List.range (count+more)).filterMap fun i => if i < count then some (f i) else none) = (List.range count).map f := by
  rw [List.range_add,List.filterMap_append]
  have first : (List.range count).filterMap (fun i => if i < count then some (f i) else none) = (List.range count).map f := by
    have all : ∀ i ∈ List.range count, i < count := fun i h => List.mem_range.mp h
    generalize List.range count = l at all ⊢
    induction l with
    | nil => rfl
    | cons a l ih => simp [all a (by simp),ih fun i h => all i (by simp [h])]
  have rest : ((List.range more).map (count + ·)).filterMap (fun i => if i < count then some (f i) else none) = [] := by
    simp [List.filterMap_eq_nil_iff]
  rw [first,rest,List.append_nil]

/-- The workers give the same list as one thread. -/
theorem sweep_eq {A : Type} (count : Nat) (f : Nat → A) (tasks : Nat) : sweep count f tasks = (List.range count).map f := by
  simp only [sweep]
  generalize h : max 1 ((count + max 1 tasks - 1)/max 1 tasks) = size
  have pos : 0 < size := by omega
  have enough : count ≤ (count + size - 1)/size*size := by
    have := Nat.div_add_mod (count + size - 1) size
    have := Nat.mod_lt (count + size - 1) pos
    rw [Nat.mul_comm]
    omega
  obtain ⟨more,eq⟩ := Nat.exists_eq_add_of_le enough
  simp only [List.flatMap_map,spawn,Task.spawn]
  rw [← List.filterMap_flatMap,blocks,eq,cut]

/-- `sweep` for the entries of a list: the results of `f` in the order of the list, with at most `tasks` workers. -/
@[inline] def parallel {A B : Type} (l : List A) (f : A → B) (tasks : Nat := 8) : List B :=
  let l := l.toArray
  (sweep l.size (fun i => l[i]?.map f) tasks).filterMap id

theorem parallel_eq {A B : Type} (l : List A) (f : A → B) (tasks : Nat) : parallel l f tasks = l.map f := by
  simp only [parallel,sweep_eq,List.size_toArray,List.getElem?_toArray]
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.range_succ_eq_map,List.filterMap_map,Function.comp_def] using ih

/-- Play the seeds from `first` on. At most `tasks` workers share the runs, eight without another number, and `trial_wins` proves that they give the same results as one thread. Compare two versions
on the same seeds. After a search, test the result on seeds that the search did not use. -/
@[inline] def trial (runs : Nat) (play : Dice → Bool) (first : Nat := 0) (tasks : Nat := 8) : Trial := ⟨(sweep runs (fun k => play (.ofSeed (first+k))) tasks).toArray⟩

theorem trial_wins (runs : Nat) (play : Dice → Bool) (first tasks : Nat) :
    (trial runs play first tasks).wins = (Array.range runs).map fun k => play (.ofSeed (first+k)) := by
  apply Array.toList_inj.mp
  simp [trial,sweep_eq]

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

/-- Compare a sample with a target. `z` counts standard deviations. With two of them and many runs, about one test in twenty
gives a wrong answer at the end of the target, so do not repeat a test until it passes. With a few runs the error can be larger, above all for a
target near zero or one. Play at least a hundred runs. -/
def Band.judge (b : Band) (won runs : Nat) (z : Rat := 2) : Verdict :=
  if runs = 0 then .unsure
  else if (won : Rat) < runs*b.low ∧ apart won runs b.low z then .below
  else if runs*b.high < (won : Rat) ∧ apart won runs b.high z then .above
  else if (b.low ≤ 0 ∨ (runs*b.low < won ∧ apart won runs b.low z)) ∧ (1 ≤ b.high ∨ ((won : Rat) < runs*b.high ∧ apart won runs b.high z)) then .inside
  else .unsure

/-- Ask if a rate lies in the target, and play only as many games as the answer needs. `score start count` plays the games from number `start` on and gives the won games, with one half for a draw, and
the number of games. The first round asks for `size`, and each further round doubles the sum. The answer comes as soon as the rate lies more than `z` standard deviations away from both ends. After
`most` the measured rate decides alone. Several looks at the same games make a wrong answer more likely, so keep `z` at three or more. -/
def Band.holds (b : Band) (most : Nat) (score : Nat → Nat → Rat × Nat) (size : Nat := 32) (z : Rat := 3) : Bool :=
  let clear (won : Rat) (runs : Nat) (p : Rat) : Bool := let d := won - runs*p; z*z*runs*(p*(1-p)) < d*d
  let rec go : Nat → Nat → Rat → Nat → Bool
    | 0,_,won,runs => runs != 0 && runs*b.low ≤ won && won ≤ runs*b.high
    | fuel+1,start,won,runs =>
      if most ≤ start then runs != 0 && runs*b.low ≤ won && won ≤ runs*b.high else
      let count := min (if start = 0 then max 1 size else start) (most-start)
      let (w,n) := score start count
      let (won,runs) := (won+w,runs+n)
      if (won < runs*b.low && clear won runs b.low) || (runs*b.high < won && clear won runs b.high) then false else
      if (b.low ≤ 0 || clear won runs b.low) && (1 ≤ b.high || clear won runs b.high) && runs*b.low ≤ won && won ≤ runs*b.high && runs != 0 then true else
      go fuel (start+count) won runs
  go most 0 0 0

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

/-! ## Choices. Write each choice once. -/

variable {A B P : Type}

/-- Choices that lose by more than `margin` to one other choice in every situation. A player has no reason to take them. -/
def dead [DecidableEq A] (choices : List A) (cases_ : List B) (value : A → B → Rat) (margin : Rat := 0) : List (A × A) :=
  choices.filterMap fun a => (choices.find? fun b => a ≠ b && !cases_.isEmpty && cases_.all fun c => value a c + margin < value b c).map (a,·)

/-- Choices that are never better than one other choice and worse in some situation. `dead` needs a loss in every situation, so it misses a
choice that ties somewhere, such as a pistol that shares its bullets with a faster gun. Two choices with equal values do not count. -/
def outdone [DecidableEq A] (choices : List A) (cases_ : List B) (value : A → B → Rat) : List (A × A) :=
  choices.filterMap fun a => (choices.find? fun b => a ≠ b && (cases_.all fun c => value a c ≤ value b c) && cases_.any fun c => value a c < value b c).map (a,·)

theorem outdone_nil [DecidableEq A] {choices : List A} {cases_ : List B} {value : A → B → Rat} (h : outdone choices cases_ value = []) {a b : A}
    (ha : a ∈ choices) (hb : b ∈ choices) (other : a ≠ b) : (∃ c ∈ cases_, value b c < value a c) ∨ ∀ c ∈ cases_, value b c ≤ value a c := by
  have none_ := Option.map_eq_none_iff.mp (List.filterMap_eq_nil_iff.mp h a ha)
  have one := List.find?_eq_none.mp none_ b hb
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,ne_eq,other,not_false_eq_true,true_and,not_and,not_exists] at one
  by_cases all : ∀ c ∈ cases_, value a c ≤ value b c
  · exact .inr fun c hc => Rat.not_lt.mp fun lt => one all c hc lt
  · simp only [Classical.not_forall] at all
    obtain ⟨c,hc,less⟩ := all
    exact .inl ⟨c,hc,Rat.not_le.mp less⟩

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

/-- Choices and moments of an offer whose worth lies outside `band`. A choice can be good at the start of a game and useless at its end, so
measure the worth at the moment of the offer. -/
def mistimed (choices : List A) (moments : List B) (worth : A → B → Rat) (band : Band) : List (A × B) :=
  choices.flatMap fun a => (moments.filter fun m => let w := worth a m; !(band.low ≤ w && w ≤ band.high)).map (a,·)

theorem mistimed_nil {choices : List A} {moments : List B} {worth : A → B → Rat} {band : Band}
    (h : mistimed choices moments worth band = []) {a : A} {m : B} (ha : a ∈ choices) (hm : m ∈ moments) :
    band.low ≤ worth a m ∧ worth a m ≤ band.high := by
  have := List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha)
  simpa using List.filter_eq_nil_iff.mp this m hm

/-- Choices whose value is at most `margin` below the best one, in the order of the input. -/
def rivals (choices : List A) (value : A → Rat) (margin : Rat := 0) : List A :=
  let rows := choices.map fun a => (a,value a)
  (rows.filter fun r => rows.all fun s => s.2 ≤ r.2 + margin).map (·.1)

/-- Items that belong to every set. If all good sets share an item, the player must take it. Without a set the answer is empty, so check the
number of sets too. -/
def shared [BEq A] (sets : List (List A)) : List A :=
  match sets with
  | [] => []
  | s :: rest => s.filter fun a => rest.all (·.contains a)

/-- All lists of two to `size` items, in the order of the input. Each item is used once. -/
def groups (items : List A) (size : Nat := 3) : List (List A) :=
  (items.foldr (fun a out => out ++ (out.filter (·.length < size)).map (a :: ·)) [[]]).filter (2 ≤ ·.length)

/-- Combinations that are worth much more than their parts. `gain` is the advantage of a set over no item. A set is listed if its gain
is at least `factor` times the sum of the single gains and more than `margin` above the best smaller part of it. -/
def combos (items : List A) (gain : List A → Rat) (size : Nat := 3) (factor : Rat := 3/2) (margin : Rat := 1/20) : List (List A × Rat) :=
  -- Each single gain can be a long simulation, so compute it once.
  let singles := (items.map fun a => max 0 (gain [a])).toArray
  (groups items.zipIdx size).filterMap fun row =>
    let g := row.map (·.1)
    let single := row.map fun (_,i) => singles.getD i 0
    let sum := single.sum
    let part := (single ++ (groups g (g.length-1)).map gain).foldl max 0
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
  deriving Inhabited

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

/-- Compare the knobs with the `levers`, which are the names of the knobs that a player should feel. The answer holds other knobs that move the
measure by more than `limit`, and levers that do not. A name without a knob counts as a lever that moves nothing. -/
def misplaced (knobs : List (Knob P)) (p : P) (measure : P → Rat) (limit : Rat) (levers : List String) (percent : Nat := 5) :
    List String × List String :=
  let strong := brittle knobs p measure limit percent
  (strong.filter (!levers.contains ·),levers.filter (!strong.contains ·))

/-- Try the value of the design, if it lies in the range, and up to `count+1` values across the range of a knob. Take the first one whose
measure is the nearest to `target`.
The measure need not rise or fall steadily. -/
def Knob.fit (k : Knob P) (p : P) (measure : P → Rat) (target : Rat) (count : Nat := 10) : Int × Rat :=
  let width := (k.high - k.low).toNat
  let values := ((List.range (count+1)).map fun i => k.low + ((width*i/(max 1 count) : Nat) : Int)).eraseDups
  let now := k.get p
  let first := if k.low ≤ now && now ≤ k.high then now else k.low
  let row (v : Int) := (v,measure (k.set p v))
  (values.filter (· != first)).foldl (init := row first) fun best v =>
    let (v,m) := row v
    if (m - target).abs < (best.2 - target).abs then (v,m) else best

/-- The distance of a rate from a target band. -/
def Band.miss (b : Band) (x : Rat) : Rat := max 0 (max (b.low - x) (x - b.high))

/-- Move a knob by chance, one to three times. Large steps of up to half the range and small steps of one are mixed, so a search can leave
a bad region and still settle on a value. A step past an end of the range stops there. -/
def mutate (knobs : List (Knob P)) (p : P) (dice : Dice) : P × Dice := Id.run do
  let (count,d) := dice.roll 3
  let mut p := p
  let mut d := d
  for _ in [0:count+1] do
    let (i,d') := d.roll knobs.length
    d := d'
    if let some k := knobs[i]? then
      let width := (k.high - k.low).toNat
      let (fine,d') := d.roll (width.log2+1)
      let most := max 1 (width/2^(fine+1))
      let (step,d') := d'.roll (2*most)
      -- Leave out the step of zero.
      let step := if step < most then step else step+1
      d := d'
      p := k.set p (max k.low (min k.high (k.get p + (step - most : Int))))
  return (p,d)

/-- Take a candidate only if it is better. -/
def better (best : P × Rat) (next : P × Rat) : P × Rat := if next.2 < best.2 then next else best

/-- Search for values of many knobs with a small `loss`, such as the sum of `Band.miss` over all targets. Each round tries `brood`
changes of the best design, and at most `tasks` workers share them, eight without another number. The number of workers does not change the result. If `loss` plays with `trial` or `sweep`, each of
these calls starts its own workers too. Then give one of both a smaller number. The search can stop at a design that is only good in its surroundings, and a design that fits
the seeds of the loss can fail on others. So test the result with new seeds. -/
def tune (knobs : List (Knob P)) (p : P) (loss : P → Rat) (rounds brood : Nat) (dice : Dice := .ofSeed 0) (tasks : Nat := 8) : P × Rat :=
  ((List.range rounds).foldl (init := ((p,loss p),dice)) fun (best,dice) _ =>
    let (next,dice) := (List.range brood).foldl (init := (([] : List P),dice)) fun (out,d) _ =>
      let (q,d) := mutate knobs best.1 d
      (q :: out,d)
    let results := parallel next (fun q => (q,loss q)) tasks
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
theorem tune_le (knobs : List (Knob P)) (p : P) (loss : P → Rat) (rounds brood : Nat) (dice : Dice) (tasks : Nat := 8) :
    (tune knobs p loss rounds brood dice tasks).2 ≤ loss p := by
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
  /-- The stock grows, and the more a player owns, the more the player gains. -/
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

/-- The correlation of two lists is at least `link`. Extra entries of the longer list do not count. A list without a change has no correlation.
The test compares squares, so it stays exact. -/
def linked (xs ys : List Rat) (link : Rat) : Bool :=
  let (xs,ys) := (xs.zip ys).unzip
  let n : Rat := xs.length
  let mean (l : List Rat) := l.sum/n
  let dx := xs.map (· - mean xs)
  let dy := ys.map (· - mean ys)
  let cov := (List.zipWith (·*·) dx dy).sum
  let size := (dx.map fun d => d*d).sum * (dy.map fun d => d*d).sum
  0 < size && if 0 ≤ link then 0 ≤ cov && link*link*size ≤ cov*cov else 0 ≤ cov || cov*cov ≤ link*link*size

/-- Find trouble in one history. Four steps are too few for inflation and for a snowball. -/
def Health.check (h : Health) (stock : List Rat) : List Trouble :=
  let gains := List.zipWith (fun a b => b - a) stock (stock.drop 1)
  let first := max h.least ((stock.head?).getD 0)
  let last := (stock.getLast?).getD 0
  let late := stock.getD (stock.length - 1 - stock.length/4) 0
  let dry := (List.range (stock.length + 1 - h.streak)).find? fun i => ((stock.drop i).take h.streak).all (· ≤ h.floor)
  (if 4 < stock.length && h.factor*first ≤ last && late < last then [.inflation] else []) ++
  (match dry with | some i => if 0 < h.streak then [.starvation i] else [] | none => []) ++
  if 4 < stock.length && (stock.head?).getD 0 < last && linked stock.dropLast gains h.link then [.snowball] else []

/-! ## Comparison of two versions -/

/-- A saved result of a version. `slack` is the change that needs no attention. -/
structure Mark where
  name : String
  value : Rat
  slack : Rat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Results that differ from the marks, with the old and the new value. A result that moved by more than its slack has both values. A mark without
a result has no new value. A result without a mark has no old value, so a new hero or item cannot enter without a review.
Update the marks only after a review of these changes. -/
def moved (marks : List Mark) (now : List (String × Rat)) : List (String × Option Rat × Option Rat) :=
  (marks.flatMap fun m =>
    let found := now.filter (·.1 == m.name)
    if found.isEmpty then [(m.name,some m.value,none)] else
      (found.filter fun r => m.slack < (r.2 - m.value).abs).map fun r => (m.name,some m.value,some r.2)) ++
  now.filterMap fun (name,v) => if marks.any (·.name == name) then none else some (name,none,some v)

/-- Without a listed change, each result has a mark. -/
theorem moved_nil {marks : List Mark} {now : List (String × Rat)} (h : moved marks now = []) {name : String} {v : Rat}
    (mem : (name,v) ∈ now) : marks.any (·.name == name) = true := by
  have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 _ mem
  simpa using this

/-- Without a listed change, each result lies within the slack of each mark with its name. -/
theorem moved_within {marks : List Mark} {now : List (String × Rat)} (h : moved marks now = []) {m : Mark} {v : Rat}
    (known : m ∈ marks) (mem : (m.name,v) ∈ now) : (v - m.value).abs ≤ m.slack := by
  have row := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 m known
  have here : (m.name,v) ∈ now.filter (·.1 == m.name) := List.mem_filter.mpr ⟨mem,by simp⟩
  have some_ : (now.filter (·.1 == m.name)).isEmpty = false := by
    cases e : now.filter (·.1 == m.name) with
    | nil => rw [e] at here; cases here
    | cons => rfl
  simp only [some_,Bool.false_eq_true,ite_false] at row
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp row) _ here
  exact Rat.not_lt.mp (by simpa using this)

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
