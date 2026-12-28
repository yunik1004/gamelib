import Gamelib.Core.Decimal
import Gamelib.Verification.Balance.Lab

/-! Skill ratings of players: the change after a match (Elo), the matches that a new player needs until the rating settles, and a season of a ladder. Use `Matchmaking` to choose an opponent.

A win chance follows the difference of two strengths. A model player has a fixed true strength, so the results say nothing about people who learn or play on a bad day. -/

namespace Gamelib.Rating
open Lab

/-- The expected wins of 1000 matches for a rating that is `gap` points higher. A gap of 400 points means ten wins for one loss. -/
def elo (gap : Int) : Nat := (1000/(1 + (10:Float).pow (-(Float.ofInt gap)/400))).round.toUInt64.toNat

structure Rule where
  /-- The greatest change after one match, from the number of matches before. A high number at the start finds the place of a new player sooner. -/
  factor : Nat → Nat := fun _ => 32
  /-- The expected wins of 1000 matches from the difference of the ratings. -/
  expect : Int → Nat := elo
instance : Inhabited Rule := ⟨{}⟩

/-- `none` is a draw. -/
def points (won : Option Bool) : Int := match won with | some true => 1000 | some false => 0 | none => 500
/-- The points that go from the second player to the first one. -/
def Rule.change (r : Rule) (a b : Int) (won : Option Bool) (played : Nat := 0) : Int := (r.factor played*(points won - r.expect (a-b)) + 500)/1000
def Rule.after (r : Rule) (a b : Int) (won : Option Bool) (played : Nat := 0) : Int × Int := let c := r.change a b won played; (a+c,b-c)
/-- A match with one change for both players makes and loses no points. -/
theorem after_sum (r : Rule) (a b : Int) (won : Option Bool) (n : Nat) : (r.after a b won n).1 + (r.after a b won n).2 = a+b := by simp only [Rule.after]; omega
/-- A win is never worse than a loss. -/
theorem win_better (r : Rule) (a b : Int) (n : Nat) : r.change a b (some false) n ≤ r.change a b (some true) n := by
  have h : (r.factor n : Int)*(0 - r.expect (a-b)) ≤ r.factor n*(1000 - r.expect (a-b)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  simp only [Rule.change,points]
  exact Int.ediv_le_ediv (by decide) (by omega)

/-- The shown ratings of a player after each match. Each rival has the shown rating as its true strength. -/
def Rule.track (r : Rule) (start strength : Int) (matches_ : Nat) (seed : Nat) : List Int := go matches_ 0 start (.ofSeed seed)
where go : Nat → Nat → Int → Dice → List Int
  | 0,_,now,_ => [now]
  | k+1,n,now,d => let (x,d) := d.roll 1000; now :: go k (n+1) (now + r.change now now (some (x < elo (strength-now))) n) d
/-- The number of matches after which the rating stays at most `near` points from the strength, up to the end of the list. -/
def settled (strength : Int) (near : Nat) (l : List Int) : Option Nat :=
  let bad := (l.zipIdx.filter fun (x,_) => near < (x-strength).natAbs).getLast?
  match bad with | none => some 0 | some (_,i) => if i+1 < l.length then some (i+1) else none
/-- The first match after which the rating is at most `near` points from the strength. It can leave this range again. -/
def reached (strength : Int) (near : Nat) (l : List Int) : Option Nat := l.findIdx? fun x => (x-strength).natAbs ≤ near

/-- A season: in each of `rounds` rounds the neighbors in the table play each other. `strengths` are the true ones, and all players start with the rating `start`. The answer holds the ratings in the same order. -/
def Rule.season (r : Rule) (strengths : Array Int) (rounds : Nat) (seed : Nat) (start : Int := 1500) : Array Int := Id.run do
  let mut now := strengths.map fun _ => start
  let mut d := Dice.ofSeed seed
  for n in [0:rounds] do
    let order := ((List.range strengths.size).mergeSort fun i j => now.getD j 0 ≤ now.getD i 0).toArray
    -- Every second round starts with the second place, so that neighbors change.
    for k in [0:order.size/2] do
      let at_ := 2*k + n%2
      if at_+1 < order.size then
        let (i,j) := (order.getD at_ 0,order.getD (at_+1) 0)
        let (x,d') := d.roll 1000
        d := d'
        let (a,b) := r.after (now.getD i 0) (now.getD j 0) (some (x < elo (strengths.getD i 0 - strengths.getD j 0))) n
        now := (now.setIfInBounds i a).setIfInBounds j b
  return now
/-- The share of pairs with a clear difference of strength that the ratings show in the right order. Pairs up to `near` points apart do not count. -/
def ordered (strengths ratings : Array Int) (near : Nat := 100) : Rat :=
  let ix := List.range strengths.size
  let pairs := ix.flatMap fun i => (ix.filter fun j => strengths.getD j 0 + near < strengths.getD i 0).map (i,·)
  if pairs.isEmpty then 1 else (pairs.countP fun (i,j) => ratings.getD j 0 < ratings.getD i 0 : Nat)/(pairs.length : Rat)

end Gamelib.Rating
