import Gamelib.Core.Spawn
import Gamelib.Verification.Balance.Lab

/-! Play many seeds and count the results. All simulations of games share these helpers, so a draw, an empty list and a seed mean the same everywhere. -/

namespace Gamelib.Lab
variable {A P : Type}

/-! ## Many seeds -/

/-- The results for the seeds from `first` on, in their order. Two samples depend on each other if their ranges of seeds overlap. -/
@[inline] def plays (runs : Nat) (play : Dice → A) (first : Nat := 0) : List A := sweep runs fun k => play (.ofSeed (first+k))

/-- `sweepWith` that leaves out the rest of the work if nobody needs the answer any more, see `Gamelib.stopped`. -/
@[inline] unsafe def sweepWithUnsafe (count : Nat) (prepare : Unit → P) (f : P → Nat → A) (tasks : Nat := 8) : List A := match held (count,prepare,f,tasks) with
  | [] => []
  | (count,prepare,f,tasks) :: _ =>
    let tasks := max 1 tasks
    let rows := (((List.range tasks).map fun part => spawn fun _ =>
      let own := prepare ()
      (((List.range count).filter (· % tasks = part)).filterMap fun k => if unsafeBaseIO (stopped k) then none else some (f own k)).toArray).map Task.get).toArray
    (List.range count).filterMap fun k => (rows.getD (k % tasks) #[])[k/tasks]?

/-- The results of `f` for all numbers below `count`, in their order. Each of the `tasks` tasks calls `prepare` once and keeps the value for itself. Use this function if many tasks that read one
large value are slow. -/
@[inline, implemented_by sweepWithUnsafe] def sweepWith (count : Nat) (prepare : Unit → P) (f : P → Nat → A) (tasks : Nat := 8) : List A :=
  let tasks := max 1 tasks
  let rows := (((List.range tasks).map fun part => spawn fun _ =>
    let own := prepare ()
    (((List.range count).filter (· % tasks = part)).map (f own)).toArray).map Task.get).toArray
  (List.range count).filterMap fun k => (rows.getD (k % tasks) #[])[k/tasks]?

/-- `plays` for games that read a lot of data, such as the rules and two decks. Each worker gets its own copy of `data`, so the workers do not wait for each other. Short games gain the most. -/
@[inline] def playsWith (data : P) (runs : Nat) (play : P → Dice → A) (first : Nat := 0) (tasks : Nat := 8) : List A :=
  sweepWith runs (fun _ => anew data) (fun data k => play data (.ofSeed (first+k))) tasks

/-- Mix an array by chance. Each order has the same chance, apart from the limits of the random numbers. -/
def Dice.shuffle (dice : Dice) (l : Array A) : Array A × Dice := Id.run do
  let mut l := l
  let mut dice := dice
  for i in [0:l.size-1] do
    let (k,d) := dice.roll (l.size-i)
    dice := d
    l := l.swapIfInBounds i (i+k)
  return (l,dice)

/-! ## Shares and rates -/

/-- The share of `l` with `ok`, or zero for an empty list. -/
def share (l : List A) (ok : A → Bool) : Rat := (l.countP ok : Nat)/(l.length : Rat)

/-- At least `k` entries pass the test. The search stops as soon as the answer is certain, because each test can play many games. -/
def atLeast (test : A → Bool) : Nat → List A → Bool
  | 0,_ => true
  | _+1,[] => false
  | k+1,a :: rest => if rest.length < k then false else if test a then atLeast test k rest else atLeast test (k+1) rest

theorem atLeast_iff {test : A → Bool} {k : Nat} {l : List A} : atLeast test k l = true ↔ k ≤ l.countP test := by
  induction l generalizing k with
  | nil => cases k <;> simp [atLeast]
  | cons a l ih =>
    cases k with
    | zero => simp [atLeast]
    | succ k =>
      have := List.countP_le_length (p := test) (l := l)
      unfold atLeast
      by_cases h : test a = true
      · rw [List.countP_cons_of_pos h]
        split
        · simp; omega
        · simp [ih]
      · rw [List.countP_cons_of_neg h]
        split
        · simp; omega
        · simp [ih]

/-- The mean, or zero for an empty list. An upper limit accepts this zero, so check first that a list which can be empty has values. For wins and games
use `Band.judge`: it answers `unsure` without a game. -/
def mean (l : List Rat) : Rat := l.sum/l.length

/-- The share of won games. A draw counts one half. Without a game the answer is one half, because nothing speaks for a side. So an empty sample looks fair: check the number of games too, or use
`Band.judgeWins`. -/
def tieRate (won ties all : Nat) : Rat := if all = 0 then 1/2 else ((2*won + ties : Nat) : Rat)/(2*all : Nat)

/-- The rate of the first side. `none` is a game without a winner. -/
def winRate (l : List (Option Bool)) : Rat := tieRate (l.count (some true)) (l.count none) l.length

/-- Compare the rate of the first side with a target. A draw counts one half. `Band.judge` alone would need a decision for each draw. The test counts half games, so it uses `3/2*z`, which is a little
stricter than `z` standard deviations of whole games. Without a game the answer is `unsure`. -/
def Band.judgeWins (b : Band) (l : List (Option Bool)) (z : Rat := 2) : Verdict :=
  b.judge (2*l.count (some true) + l.count none) (2*l.length) (3/2*z)

private theorem counts (l : List (Option Bool)) : l.count (some true) + l.count (some false) + l.count none = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with _ | _ | _ <;> simp <;> omega

private theorem swapped (l : List (Option Bool)) (b : Bool) : (l.map (·.map (!·))).count (some b) = l.count (some !b) := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with _ | _ | _ <;> cases b <;> simp_all

private theorem swapped_none (l : List (Option Bool)) : (l.map (·.map (!·))).count none = l.count none := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with _ | _ | _ <;> simp_all

/-- The rates of both sides have the sum one, also with draws and without a game. -/
theorem winRate_swap (l : List (Option Bool)) : winRate l + winRate (l.map (·.map (!·))) = 1 := by
  unfold winRate tieRate
  rw [swapped,swapped_none,List.length_map]
  split
  · decide +kernel
  · rename_i h
    have all : (2*l.count (some true) + l.count none) + (2*l.count (some !true) + l.count none) = 2*l.length := by have := counts l; simp; omega
    have pos : ((2*l.length : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2*l.length ≠ 0)
    have sum : ((2*l.count (some true) + l.count none : Nat) : Rat) + ((2*l.count (some !true) + l.count none : Nat) : Rat) = ((2*l.length : Nat) : Rat) := by exact_mod_cast all
    grind

end Gamelib.Lab
