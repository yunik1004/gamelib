import Gamelib.Verification.Balance.Lab

/-! Dice, targets, choices, combinations, parameters, money and saved results of the balance laboratory. -/
namespace GamelibTest.BalanceLab
open Gamelib Lab

/-! Dice -/
def stream (seed count : Nat) : List Nat := Id.run do
  let mut d := Dice.ofSeed seed
  let mut out := []
  for _ in [0:count] do
    let (n,d') := d.roll 1000
    out := out ++ [n]
    d := d'
  return out
#guard stream 5 20 == stream 5 20
-- The dice of a seed must not repeat the dice of the next seed one roll later.
#guard (List.range 50).all fun s => (stream s 20).drop 1 != (stream (s+1) 20).take 19
#guard (List.range 50).all fun s => (stream (s+1) 20).drop 1 != (stream s 20).take 19
#guard ((Dice.ofSeed 1).roll 0).1 == 0
#guard let n := (trial 10000 fun d => (d.chance 30).1).won; 2850 < n && n < 3150
#guard (trial 50 (fun d => (d.chance 30).1) 100).wins == (trial 150 fun d => (d.chance 30).1).wins.extract 100 150

/-! Rates and targets -/
#guard (trial 0 fun _ => true).rate == 0
#guard (Trial.mk #[true,true,false,false]).flips ⟨#[true,false,true,false]⟩ == ([1],[2])
def band : Band := ⟨45/100,55/100⟩
#guard band.judge 500 1000 == .inside
#guard band.judge 5 10 == .unsure
#guard band.judge 0 0 == .unsure
#guard band.judge 460 1000 == .unsure
#guard band.judge 400 1000 == .below
#guard band.judge 600 1000 == .above
#guard (Band.mk 0 (1/10)).judge 0 100 == .inside
#guard (Band.mk (9/10) 1).judge 100 100 == .inside
#guard (Band.mk 0 0).judge 1 10 == .above
#guard band.miss (1/2) == 0 && band.miss (2/5) == 1/20 && band.miss (3/5) == 1/20

/-! Choices -/
def value : Nat → Nat → Rat := fun a c => ([[3,1],[2,2],[1,0]].getD a []).getD c 0
#guard dead [0,1,2] [0,1] value == [(2,0)]
#guard dead [0,1,2] [0,1] value 1 == []
#guard dominant [0,1,2] [0,1] value == []
#guard dominant [0,1,2] [0] value == [0]
#guard dominant [0] [0] value == [] && dominant [0,1] [] value == [] && dead [0,1] [] value == []
-- Choice 0 is good in one case and worse than chance in the other one. `dead` does not find it.
def split : Nat → Nat → Rat := fun a c => ([[3,0],[2,2]].getD a []).getD c 0
#guard dead [0,1] [0,1] split == [] && trap [0,1] [0,1] split (fun _ => 1) == [(0,1)]
#guard trap [0,1] [0,1] split (fun _ => 1) 1 == []
example (h : trap [0,1] [0,1] split (fun _ => 1) = []) : 1 ≤ split 0 1 + 0 := trap_nil h (by simp) (by simp)
example {b : Nat} (h : 0 ∈ dominant [0,1,2] [0] value) (hb : b ∈ [0,1,2]) (other : 0 ≠ b) : value b 0 + 0 < value 0 0 :=
  dominant_sound h hb other (by simp)

/-! Combinations -/
#guard groups [1,2,3] 2 == [[2,3],[1,3],[1,2]]
#guard (groups [1,2,3,4] 3).length == 10
#guard (groups [1,2,3] 1).isEmpty
def worth (l : List Nat) : Rat := (l.length : Rat)/10 + if l.contains 1 && l.contains 3 then 1/2 else 0
#guard combos [1,2,3] worth 2 == [([1,3],7/10)]
-- The third item adds more than the margin, so the larger set counts too.
#guard (combos [1,2,3] worth 3).map (·.1) == [[1,3],[1,2,3]]
#guard combos [1,2,3] (fun l => (l.length : Rat)) == []

/-! Parameters -/
def knobs : List (Knob (Int × Int)) := [⟨"a",(·.1),fun p v => (v,p.2),0,10⟩,⟨"b",(·.2),fun p v => (p.1,v),0,100⟩]
#guard (corners knobs (5,50)).map (·.2) == [(5,50),(0,50),(10,50),(5,0),(5,100),(0,0),(10,100)]
#guard stress knobs (5,50) (fun p => p.1 != 0) == ["a low","all low"]
#guard stress knobs (5,50) (fun p => p.1 + p.2 < 110) == ["all high"]
#guard stress ([] : List (Knob Nat)) 3 (fun _ => true) == ["no knobs"]
#guard outside knobs (11,100) == ["a"]
def measure (p : Int × Int) : Rat := p.1 + (p.2 : Rat)/100
#guard sway knobs (5,50) measure == [("a",1),("b",1/50)]
#guard brittle knobs (5,50) measure (1/10) == ["a"]
#guard sway knobs (10,0) (fun p => p.1) == [("a",1),("b",0)]
#guard (knobs.map fun k => (k.fit (5,50) measure (72/10)).1) == [7,100]
#guard let (p,loss) := tune knobs (0,0) (fun p => ((p.1-7 : Int) : Rat).abs + ((p.2-31 : Int) : Rat).abs) 30 20; p == (7,31) && loss == 0
#guard (tune knobs (3,4) (fun _ => 1) 3 5) == ((3,4),1)
#guard (tune ([] : List (Knob Nat)) 3 (fun _ => 1) 2 2) == (3,1)
-- Different dice give different searches.
#guard (mutate knobs (5,50) (.ofSeed 1)).1 != (mutate knobs (5,50) (.ofSeed 2)).1

/-! Money -/
def health : Health := {}
#guard health.check [10,12,14,16,18,20] == []
#guard health.check [10,20,40,80,160,320] == [.inflation,.snowball]
#guard health.check [10,45,50,50,50,50,50,50,50] == []
#guard health.check [10,5,0,0,0,4] == [.starvation 2]
#guard health.check [10,5,0,0,4,0] == []
#guard health.check [] == []
#guard health.check [0] == []

/-! Real players -/
#guard agree [(1,10),(2,20),(3,30)] == some 1
#guard agree [(3,10),(2,20),(1,30)] == some 0
#guard agree [(1,10),(1,20),(2,20)] == some (3/4)
#guard agree [(1,10)] == none && agree [(1,10),(2,10)] == none
#guard drift [(1,2),(5,2)] == 2 && drift [] == 0

/-! Saved results -/
#guard moved [⟨"a",1/2,1/50⟩,⟨"b",1/2,1/50⟩,⟨"c",1,0⟩] [("a",51/100),("b",3/5)] ==
  [("b",some (1/2),some (3/5)),("c",some 1,none)]
-- A new result needs a mark.
#guard moved [⟨"a",1,0⟩] [("a",1),("d",5)] == [("d",none,some 5)]
#guard moved [] [("a",1)] == [("a",none,some 1)]
example {marks : List Mark} {v : Rat} (h : moved marks [("a",v)] = []) : marks.any (·.name == "a") = true :=
  moved_nil (v := v) h (by simp)
end GamelibTest.BalanceLab
