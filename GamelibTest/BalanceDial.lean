import Gamelib.Verification.Balance.Dial

/-! Choices of an amount: known curves, curves with noise, the share of false answers and the number of seeds that finds a real best amount. -/
namespace GamelibTest.BalanceDial
open Gamelib Lab

def curve (l : List Rat) : Dial := .exact (l.zipIdx.map fun (x,i) => ((i : Int),x))

/-! Known curves without noise. -/
#guard (curve [0,3,5,4,1]).verdict 1 == .inside 2 && (curve [0,1,2,3,4]).verdict 1 == .most && (curve [4,3,2,1,0]).verdict 1 == .least
#guard (curve [2,2,2]).verdict 0 == .flat && (curve [5,0,5]).verdict 1 == .either && (curve [1,2]).verdict 0 == .most
-- A great margin turns a small difference into no choice.
#guard (curve [0,3,5,4,1]).verdict 4 == .most && (curve [0,3,5,4,1]).verdict 5 == .flat && (curve [0,3,5,4,1]).verdict (39/10) == .inside 2
-- A plateau that reaches the end is no best amount inside the range: the greatest amount is always right.
#guard (curve [0,5,5,5]).verdict 1 == .most && (curve [0,5,6,5]).verdict 1 == .most && (curve [0,5,6,5]).verdict 0 == .inside 2
#guard (curve [0,3,5,4,1]).best == some 2 && (curve [3,3]).best == some 0 && (curve []).best == none && (curve [0,4,5,1]).left 1 == [1,2]
-- Broken tables decide nothing.
#guard [curve [],curve [1],.exact [(2,1),(1,5),(3,2)],.exact [(1,1),(1,5),(3,2)],{curve [1,2,1] with means := #[1]},default].all fun d => d.verdict 0 == .unsure
example : (curve [0,3,1]).verdict 1 ≠ .unsure := Dial.exact_decides (by decide +kernel)

/-! The same amount in several situations. -/
#guard Dial.shift [curve [0,5,0],curve [5,0,0]] 1 == .moves && Dial.shift [curve [0,5,4],curve [0,4,5]] 1 == .same 1 && Dial.shift [curve [0,5,4],curve [0,4,5]] 0 == .moves
#guard Dial.shift [curve [0,5,0]] 1 == .same 1 && Dial.shift [] 1 == .unsure && Dial.shift [curve [0,1],curve [0,1,2]] 0 == .unsure
example : ∃ d ∈ [curve [0,5],curve [5,0]], ∃ j < d.size, d.mean 0 + 1 < d.mean j :=
  Dial.shift_moves (z := 5/2) (by decide +kernel) (by decide)

/-! Runs. Each row holds one result for each seed. -/
/-- Wins for amounts whose true chances are known, in percent. `same` gives all amounts the same luck. -/
def runs (chances : List Nat) (seeds first : Nat) (same : Bool := true) : Dial :=
  .paired (chances.zipIdx.map fun (p,i) => ((i : Int),(List.range seeds).map fun k => if ((Dice.ofSeed (first + k + if same then 0 else 1000000*i)).roll 100).1 < p then 1 else 0))
#guard (Dial.paired [(0,[0,1,0,1]),(1,[1,1,1,1])] 4).means == #[1/2,1] && (Dial.paired [(0,[0,1,0,1]),(1,[1,1,1,1])] 4).noise == #[#[0,1/12],#[1/12,0]]
-- Few seeds, rows of different lengths and one seed have no known noise.
#guard [Dial.paired [(0,[0,0]),(1,[1,1])],.paired [(0,[0,1,0]),(1,[1,1])] 2,.paired [(0,[0]),(1,[1])] 1,.paired [] 0].all fun d => d.verdict 0 == .unsure
/-- The positions of these answers. -/
def count (tries : Nat) (dial : Nat → Dial) (margin : Rat) (ok : Pull → Bool) : Nat := (List.range tries).countP fun k => ok ((dial (700000000+100000*k)).verdict margin)
def isInside : Pull → Bool | .inside _ => true | _ => false
-- A real best amount inside the range is found on 20 of 20 seed sets, also without common luck.
#guard count 20 (runs [40,50,58,50,40] 600) 0 (· matches .inside 2 | .inside 1 | .inside 3) == 20
#guard 18 ≤ count 20 (runs [40,50,58,50,40] 900 · false) 0 isInside
-- Rising chances and equal chances are told apart from it.
#guard count 20 (runs [40,45,50,55,60] 600) (2/100) (· == .most) == 20 && count 20 (runs [60,55,50,45,40] 600) (2/100) (· == .least) == 20
#guard 18 ≤ count 20 (runs [50,50,50,50,50] 6000 · false) (5/100) (· == .flat)
-- Too few runs decide nothing.
#guard 18 ≤ count 20 (runs [48,50,52,50,48] 60 · false) 0 (· == .unsure)
-- Without a best amount inside the range, a false `inside` is rare: at most 1 in 30 for equal chances and for a plateau at the upper end.
#guard count 300 (runs [50,50,50,50,50] 200 · false) 0 isInside ≤ 10 && count 300 (runs [30,50,50,50,50] 200 · false) 0 isInside ≤ 10

/-! Won and played games, and a mean over opponents. -/
#guard (Dial.counted [(0,40,100),(1,60,100)]).means == #[2/5,3/5] && (Dial.counted [(0,0,50),(1,50,50)]).verdict (1/10) == .most && (Dial.counted [(0,0,0),(1,5,9)]).verdict 0 == .unsure
#guard (Dial.counted [(0,400,1000),(1,600,1000),(2,450,1000)]).verdict (2/100) == .inside 1 && (Dial.counted [(0,4,10),(1,6,10),(2,4,10)]).verdict (2/100) == .unsure
#guard (Dial.mix [curve [0,4,2],curve [2,0,4]]).means == #[1,2,3] && (Dial.mix []).verdict 0 == .unsure && (Dial.mix [curve [0,1],curve [0,1,2]]).verdict 0 == .unsure
#guard let d := Dial.paired [(0,[0,1,0,1]),(1,[1,1,1,1])] 4; (Dial.mix [d,d]).noise == #[#[0,1/24],#[1/24,0]] && (Dial.mix [d,.paired [(0,[1]),(1,[1])]]).noise == #[]
-- The noise of two separate amounts adds up, and an exact amount adds nothing.
#guard let d := Dial.apart [(1,1/2,0),(2,3/5,1/100),(3,1/2,3/100)]; d.spread 0 1 == 1/100 && d.spread 1 2 == 4/100 && d.spread 2 2 == 0 && d.verdict 0 == .unsure
#guard (Dial.apart [(1,1/2,0),(2,3/5,1/10000),(3,1/2,1/10000)]).verdict 0 == .inside 2

end GamelibTest.BalanceDial
