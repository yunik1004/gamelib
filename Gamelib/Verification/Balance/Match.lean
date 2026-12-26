import Gamelib.Verification.Balance.Luck
import Gamelib.Verification.Balance.Metagame
import Gamelib.Verification.Balance.Sample

/-! Games of two sides: the rate of a side, the advantage of the first player, both seats of a pair and tables of everybody against everybody. A simulation gives an instance of `Match` for its
record. Then all these questions have the same answer for draws and for empty lists. -/

namespace Gamelib.Lab

/-- The record of one game between two sides. -/
class Match (R : Type) where
  /-- The first side won. A game without a winner has the value `none`. -/
  won : R → Option Bool
  /-- The first side had the first turn. -/
  began : R → Bool := fun _ => true
  /-- The lead of the first side after each round. -/
  course : R → Course

variable {R : Type} [Match R]

/-- The share of games that the first side wins. A draw counts one half, and an empty list gives one half. -/
def rate (l : List R) : Rat := winRate (l.map Match.won)

/-- For each game, whether the side with the first turn won. -/
def opened (l : List R) : List (Option Bool) := l.map fun x => (Match.won x).map (· == Match.began x)

/-- The share of games that the side with the first turn wins. A draw counts one half. -/
def openers (l : List R) : Rat := winRate (opened l)

def courses (l : List R) : List Course := l.map Match.course

/-- The rate of `a` against `b` over both seats. `ab` holds the games with `a` as the first side, and `ba` those with `b` as the first side. Use other seeds for each list. -/
def bothSeats (ab ba : List R) : Rat := (rate ab + 1 - rate ba)/2

/-! ## Everybody against everybody -/

/-- The games of all pairs. The players are the numbers below `size`. -/
structure Pairs (R : Type) where
  size : Nat
  /-- The games of player `i` as the first side against player `j`, for `i < j`. -/
  rows : List ((Nat × Nat) × List R)
  deriving Repr, Inhabited

/-- Play each pair once. `play i j start` plays `runs` games from the seed `start` on. Each pair has a range of seeds of its own. With shared seeds, the results of the pairs would depend on each
other. -/
def Pairs.of (size runs : Nat) (play : Nat → Nat → Nat → List R) (first : Nat := 0) : Pairs R :=
  {size,rows := (List.range size).flatMap fun i => (List.range size).filterMap fun j =>
    if i < j then some ((i,j),play i j (first + (max 100000 runs)*(i*size+j))) else none}

namespace Pairs
def reports (t : Pairs R) : List R := t.rows.flatMap (·.2)
/-- The rate of one player against another one. A player against itself has one half. A pair without a game has one half too, so look at `thin`. -/
def rate (t : Pairs R) (i j : Nat) : Rat :=
  if i = j then 1/2 else if i < j then Lab.rate ((t.rows.lookup (i,j)).getD []) else 1 - Lab.rate ((t.rows.lookup (j,i)).getD [])
def all (t : Pairs R) : List Nat := List.range t.size
/-- The mean rate against the other players. -/
def mean (t : Pairs R) (i : Nat) : Rat := fieldRate t.rate ((t.all.filter (· != i)).map (·,1)) i
/-- The rates as an array, so that later checks do not read the games again. -/
def rates (t : Pairs R) : Array (Array Rat) := (t.all.map fun i => (t.all.map (t.rate i)).toArray).toArray
/-- Pairs with fewer than `least` games. Their rates say little, and a pair without a game looks fair. -/
def thin (t : Pairs R) (least : Nat) : List (Nat × Nat) :=
  t.all.flatMap fun i => t.all.filterMap fun j => if i < j && ((t.rows.lookup (i,j)).getD []).length < least then some (i,j) else none
end Pairs

/-- Read an array of rates. Missing entries give one half. -/
def look (a : Array (Array Rat)) (i j : Nat) : Rat := (a.getD i #[]).getD j (1/2)

end Gamelib.Lab
