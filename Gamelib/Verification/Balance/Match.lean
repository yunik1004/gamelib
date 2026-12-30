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

/-! ## More than one game between the same two sides -/

/-- A match of several games. `won` and `began` tell of the match, and `games` are in their order. -/
structure Series (R : Type) where
  won : Option Bool
  began : Bool
  games : List R
  deriving Repr, Inhabited

/-- The course counts won games. -/
instance : Match (Series R) := {won := (·.won),began := (·.began),course := fun x =>
  ⟨((x.games.foldl (init := (([] : List Int),(0 : Int))) fun (l,n) g => let n := n + (match Match.won g with | some true => 1 | some false => -1 | none => 0); (n :: l,n)).1).reverse,x.won⟩}

/-- Play games until a side has won more than half of `best`. `play k begins dice` plays the game `k`, counted from zero, and `begins` says that the first side has the first turn. `next` answers who begins
after a game that a side won: `true` stands for the first side. A game without a winner counts for nobody, and the other side begins the next one. After `2*best` games the side with more won games wins. -/
def bestOf (best : Nat) (play : Nat → Bool → Dice → R) (next : (won : Bool) → Bool) (dice : Dice) (began : Bool := true) : Series R := Id.run do
  let mut games : List R := []
  let mut wins := (0,0)
  let mut begins := began
  let mut dice := dice
  for k in [0:2*best] do
    if best < 2*wins.1 || best < 2*wins.2 then break
    let one := play k begins dice
    dice := Dice.ofSeed ((dice.roll 1000000007).1+1)
    games := one :: games
    match Match.won one with
    | some w => wins := if w then (wins.1+1,wins.2) else (wins.1,wins.2+1)
                begins := next w
    | none => begins := !begins
  return {won := if wins.2 < wins.1 then some true else if wins.1 < wins.2 then some false else none,began,games := games.reverse}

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
  let pairs := (List.range size).flatMap fun i => ((List.range size).filter (i < ·)).map (i,·)
  -- All pairs play at the same time.
  {size,rows := sweep pairs.length (fun k => let (i,j) := pairs.getD k (0,0); ((i,j),play i j (first + (max 100000 runs)*(i*size+j)))) pairs.length}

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
