import Gamelib.Verification.Balance.Players
import Gamelib.Verification.Balance.Strong.Score

/-! Players that improve. Give the numbers of a player as `Knob`s, for example the weights of its features, and a function that plays one game with these numbers. `sharpen` searches for better
numbers with a fixed budget, `league` lets the
player improve against itself and its older versions, and `exploit` searches for the numbers that beat one fixed player.

All tests use seeds that the search did not use, see `Practice.apart`. A search that finds nothing proves nothing: another feature or a greater budget can still find a better player. -/

namespace Gamelib.Lab
variable {P V M : Type}

/-- The sum of features with these weights. The features and the weights have the same order. -/
def dot (weights features : Array Int) : Int := (Array.zipWith (· * ·) weights features).foldl (· + ·) 0
/-- The player who takes the move with the greatest sum. -/
def Player.weighs (moves : V → Array M) (features : V → M → Array Int) (weights : Array Int) (name : String := "weights") : Player V M :=
  .greedy moves (fun v x => dot weights (features v x)) name
/-- One knob for each name of a feature. -/
def weightKnobs (names : List String) (low high : Int) : List (Knob (Array Int)) :=
  names.zipIdx.map fun (name,i) => {name,get := (·.getD i 0),set := fun w x => w.setIfInBounds i x,low,high}

/-- The budget of a search. Each round tries `brood` changes of the best numbers in `runs` games each, and each round has new seeds. The test plays `check` games on later seeds. -/
structure Practice where
  rounds : Nat := 20
  brood : Nat := 16
  runs : Nat := 60
  check : Nat := 1000
  first : Nat := 0
  tasks : Nat := 8
  deriving Repr, DecidableEq, Inhabited
namespace Practice
/-- The first seed of the test. -/
def fresh (c : Practice) : Nat := c.first+c.rounds*c.runs
def next (c : Practice) : Practice := {c with first := c.fresh+c.check}
/-- The games of the search: `rounds*(brood+1)*runs` games in all. -/
def games (c : Practice) : Nat := c.rounds*(c.brood+1)*c.runs
/-- The seed of game `k` in round `r` is never a seed of the test. -/
theorem apart (c : Practice) {r k j : Nat} (hr : r < c.rounds) (hk : k < c.runs) : c.first+r*c.runs+k ≠ c.fresh+j := by
  have : (r+1)*c.runs ≤ c.rounds*c.runs := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at this
  unfold fresh
  omega
end Practice

/-- Search for better numbers. `play p seed` gives the points of a game with the numbers `p`. A round compares the best numbers with their changes on the same new seeds, so a lucky result does
not stay. A stopped game counts as a loss. -/
def sharpen (knobs : List (Knob P)) (start : P) (play : P → Nat → Option Int) (c : Practice := {}) : P :=
  (List.range c.rounds).foldl (init := start) fun best r =>
    let (next,_) := (List.range c.brood).foldl (init := (#[best],Dice.ofSeed (c.first+r))) fun (out,d) _ => let (q,d) := mutate knobs best d; (out.push q,d)
    -- All games of a round share the workers. Each game reads its own copy of the numbers.
    let points := (sweep (next.size*c.runs) (fun k => match play (anew (next.getD (k/c.runs) best)) (c.first+r*c.runs+k%c.runs) with | some x => x | none => -1000) c.tasks).toArray
    let sum (i : Nat) : Int := (points.extract (i*c.runs) ((i+1)*c.runs)).foldl (· + ·) 0
    next.getD ((best? (Array.range next.size) sum).getD 0) best

/-- The result of a search for a better player. -/
structure Found (P : Type) where
  best : P
  /-- The start and the best numbers in the games of the test. -/
  before : ScoreSum
  after : ScoreSum
  deriving Repr, Inhabited

/-- How much a tuned opponent wins against one fixed player. `play p seed` plays the numbers `p` against the fixed player and gives the points of the numbers. Read `after.share`, or `after.above`
with the value of a fair game. A small gain
means only that this family of players and this budget found no hole. -/
def exploit (knobs : List (Knob P)) (start : P) (play : P → Nat → Option Int) (c : Practice := {}) : Found P :=
  let best := sharpen knobs start play c
  {best,before := .run c.check (play start) c.fresh c.tasks,after := .run c.check (play best) c.fresh c.tasks}

/-- A player that improved against its own older versions. -/
structure League (P : Type) where
  /-- All versions that entered, the newest one first. The start is the last entry. -/
  pool : List P
  /-- The tests of each generation against the newest version of the pool. Only a player that surely wins enters. -/
  tests : List ScoreSum
  deriving Repr, Inhabited
def League.best [Inhabited P] (l : League P) : P := l.pool.headD default

/-- Let the player improve in `generations`. In each one the search plays against all versions in the pool in turn, so an answer to the newest version that loses to an old one does not win. `play
p q seed` gives the points of `p` against `q`. -/
def league (knobs : List (Knob P)) (start : P) (play : P → P → Nat → Option Int) (generations : Nat) (c : Practice := {}) : League P :=
  let (l,_) := (List.range generations).foldl (init := (({pool := [start],tests := []} : League P),c)) fun (l,c) _ =>
    let pool := l.pool.toArray
    let last := pool.getD 0 start
    let p := sharpen knobs last (fun p seed => play p (pool.getD (seed/2%pool.size) last) seed) c
    let test := ScoreSum.run c.check (play p last) c.fresh c.tasks
    ({pool := if test.above then p :: l.pool else l.pool,tests := l.tests ++ [test]},c.next)
  l
end Gamelib.Lab
