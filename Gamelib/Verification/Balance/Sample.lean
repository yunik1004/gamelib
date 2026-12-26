import Gamelib.Core.Spawn
import Gamelib.Verification.Balance.Lab

/-! Play many seeds and count the results. All simulations of games share these helpers, so a draw, an empty list and a seed mean the same everywhere. -/

namespace Gamelib.Lab
variable {A P : Type}

/-! ## Many seeds -/

/-- The results for the seeds from `first` on, in their order. Two samples depend on each other if their ranges of seeds overlap. -/
def plays (runs : Nat) (play : Dice → A) (first : Nat := 0) : List A := sweep runs fun k => play (.ofSeed (first+k))

/-- The results of `f` for all numbers below `count`, in their order. Each of the `tasks` tasks calls `prepare` once and keeps the value for itself. Use this function if many tasks that read one large value are slow. -/
def sweepWith (count : Nat) (prepare : Unit → P) (f : P → Nat → A) (tasks : Nat := 8) : List A :=
  let tasks := max 1 tasks
  let rows := (((List.range tasks).map fun part => spawn fun _ =>
    let own := prepare ()
    (((List.range count).filter (· % tasks = part)).map (f own)).toArray).map Task.get).toArray
  (List.range count).filterMap fun k => (rows.getD (k % tasks) #[])[k/tasks]?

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

/-- The mean, or zero for an empty list. -/
def mean (l : List Rat) : Rat := l.sum/l.length

/-- The share of won games. A draw counts one half. Without a game the answer is one half, because nothing speaks for a side. So an empty sample looks fair: check the number of games too, or use `Band.judgeWins`. -/
def tieRate (won ties all : Nat) : Rat := if all = 0 then 1/2 else ((2*won + ties : Nat) : Rat)/(2*all : Nat)

/-- The rate of the first side. `none` is a game without a winner. -/
def winRate (l : List (Option Bool)) : Rat := tieRate (l.count (some true)) (l.count none) l.length

/-- Compare the rate of the first side with a target. A draw counts one half. `Band.judge` alone would need a decision for each draw. The test counts half games, so it uses `3/2*z`, which is a little stricter than `z`
standard deviations of whole games. Without a game the answer is `unsure`. -/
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
