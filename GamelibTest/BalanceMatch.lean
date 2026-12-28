import Gamelib.Simulation.CardFight
import Gamelib.Verification.Balance.Match

/-! Shared helpers of the simulations: seeds in their order, shares, draws, empty lists and tables of pairs. -/
open Gamelib Lab

/-! ## Seeds -/

#guard plays 5 (fun d => d) 3 == [3,4,5,6,7].map Dice.ofSeed
#guard plays 0 (fun d => d) == [] && plays 1 (fun d => d) 9 == [Dice.ofSeed 9]

/-- More tasks than work, one task and no task. -/
def spread (count tasks : Nat) : List (Nat × Nat) := sweepWith count (fun _ => 7) (fun own k => (own,k)) tasks
-- Own copies of the data change no result.
#guard (List.range 12).all fun n => [1,3,8].all fun t => playsWith #[3,5] n (fun l d => l.map fun k => (d.roll k).1) 4 t == plays n (fun d => #[3,5].map fun k => (d.roll k).1) 4
#guard [0,1,2,3,8,50].all fun tasks => [0,1,7,8,9,30].all fun count => spread count tasks == (List.range count).map (7,·)

/-! ## Order by chance -/

def mixed (n seed : Nat) : List Nat := ((Dice.ofSeed seed).shuffle (Array.range n)).1.toList
#guard (List.range 20).all fun s => (mixed 9 s).mergeSort == List.range 9
#guard mixed 0 1 == [] && mixed 1 1 == [0]
-- Each of the six orders of three cards comes about 1000 times in 6000 tries. An order without the last step would be missing.
#guard let l := (List.range 6000).map (mixed 3); let rows := l.eraseDups; rows.length == 6 && rows.all fun r => 900 ≤ l.count r && l.count r ≤ 1100
-- An empty array and an array with one card need no roll, so the dice stay the same.
#guard let (l,d) := (Dice.ofSeed 5).shuffle (#[] : Array Nat); l.isEmpty && d == Dice.ofSeed 5
#guard ((Dice.ofSeed 5).shuffle #[4]).2 == Dice.ofSeed 5

/-! ## Shares and draws -/

#guard [0,1,2,3,4].map (atLeast (· % 2 = 0) · [0,1,2,3]) == [true,true,true,false,false] && atLeast (fun _ : Nat => true) 0 [] && !atLeast (fun _ : Nat => true) 1 []
example (l : List Nat) (k : Nat) (h : k ≤ l.countP (· < 5)) : atLeast (· < 5) k l = true := atLeast_iff.2 h

#guard share [1,2,3,4] (· < 2) == 1/4 && share ([] : List Nat) (fun _ => true) == 0
#guard mean [1,2,6] == 3 && mean [] == 0
#guard winRate [some true,some false,none] == 1/2 && winRate [some true,none] == 3/4 && winRate [some false] == 0 && winRate [] == 1/2
#guard tieRate 0 0 0 == 1/2 && tieRate 0 4 4 == 1/2 && tieRate 3 0 4 == 3/4
example (l : List (Option Bool)) : winRate l + winRate (l.map (·.map (!·))) = 1 := winRate_swap l

def half : Band := ⟨45/100,55/100⟩
def draws (won lost ties : Nat) : List (Option Bool) := List.replicate won (some true) ++ List.replicate lost (some false) ++ List.replicate ties none
-- With 2000 draws and 1500 wins on each side the game is fair. A count of wins alone calls the same games unfair.
#guard half.judgeWins (draws 1500 1500 2000) == .inside
#guard half.judge 1500 5000 == .below
#guard half.judgeWins (draws 3000 1500 500) == .above
-- Without a game, and with a few games, nothing is sure.
#guard half.judgeWins [] == .unsure && half.judgeWins (draws 5 5 0) == .unsure
-- Without draws, `judgeWins` decides a little later than `judge`, and it never decides against it.
#guard (List.range 201).all fun won => let v := half.judgeWins (draws won (200-won) 0); v == .unsure || v == half.judge won 200

/-! ## Records and tables -/

/-- The first side has `mine` points and the second one has `theirs`. -/
structure Game where
  mine : Nat
  theirs : Nat
  start : Bool := true
  deriving Repr, Inhabited
instance : Lab.Match Game where
  won x := if x.mine = x.theirs then none else some (decide (x.theirs < x.mine))
  began x := x.start
  course x := ⟨[(x.mine : Int) - x.theirs],none⟩

#guard rate [(⟨3,1,true⟩ : Game),⟨1,3,true⟩,⟨2,2,true⟩,⟨4,0,true⟩] == 5/8 && rate ([] : List Game) == 1/2
-- The first side wins both games, but it had the first turn in only one of them.
#guard openers [(⟨3,1,true⟩ : Game),⟨3,1,false⟩] == 1/2 && openers [(⟨1,3,false⟩ : Game)] == 1 && openers [(⟨2,2,false⟩ : Game)] == 1/2
#guard courses [(⟨3,1,true⟩ : Game)] == [⟨[2],none⟩]
-- The first seat wins each game here, so both seats together are fair.
#guard bothSeats [(⟨3,1,true⟩ : Game)] [(⟨3,1,true⟩ : Game)] == 1/2 && bothSeats [(⟨3,1,true⟩ : Game)] [(⟨1,3,true⟩ : Game)] == 1 && bothSeats ([] : List Game) [] == 1/2

/-- The higher number wins two of three games, and the seed shows which seeds a pair used. -/
def pairs : Pairs Game := .of 3 6 (fun i j start => (List.range 6).map fun k => if (start+k) % 3 = 0 then ⟨2,1,true⟩ else ⟨i,j,true⟩) 10
#guard pairs.rate 0 1 == 1/3 && pairs.rate 1 0 == 2/3 && pairs.rate 2 2 == 1/2 && pairs.reports.length == 18
#guard pairs.mean 2 == 2/3 && pairs.mean 1 == 1/2
#guard (List.range 3).all fun i => (List.range 3).all fun j => look pairs.rates i j == pairs.rate i j && pairs.rate i j + pairs.rate j i == 1
#guard look pairs.rates 7 0 == 1/2 && look #[] 0 0 == 1/2

/-- The first seed of each pair. -/
def seeds (runs : Nat) : List Nat := (Pairs.of 4 runs (fun _ _ start => [(⟨start,0,true⟩ : Game)]) 5).reports.map (·.mine)
-- No pair uses a seed of another pair, also with more games than the usual distance.
#guard [1,100000,250000].all fun runs => let l := seeds runs; l.length == 6 && (l.zip (l.drop 1)).all fun (a,b) => a+runs ≤ b
-- A pair without games looks fair, and `thin` finds it.
#guard let t : Pairs Game := {pairs with rows := pairs.rows.drop 1}; t.rate 0 1 == 1/2 && t.thin 1 == [(0,1)] && t.thin 7 == [(0,1),(0,2),(1,2)] && pairs.thin 6 == []
