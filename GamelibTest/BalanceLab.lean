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
-- Fixed numbers, so that a change of the dice cannot pass unseen. It would change every saved result.
#guard stream 5 6 == [937,46,147,829,156,565]
-- The dice of a seed must not repeat the dice of the next seed one roll later.
#guard (List.range 50).all fun s => (stream s 20).drop 1 != (stream (s+1) 20).take 19
#guard (List.range 50).all fun s => (stream (s+1) 20).drop 1 != (stream s 20).take 19
#guard ((Dice.ofSeed 1).roll 0).1 == 0
#guard let n := (trial 10000 fun d => (d.chance 30).1).won; 2850 < n && n < 3150
#guard (trial 50 (fun d => (d.chance 30).1) 100).wins == (trial 150 fun d => (d.chance 30).1).wins.extract 100 150

/-! Rates and targets -/
#guard (trial 0 fun _ => true).rate == 0
/-- One thread, as a comparison for the workers. -/
def alone (runs first : Nat) (play : Dice → Bool) : Array Bool := (Array.range runs).map fun k => play (.ofSeed (first+k))
-- The number of workers changes nothing, also with no worker, with more workers than runs and with a last block that is not full.
#guard [0,1,7,8,9,64,65].all fun runs => [0,1,3,8,100].all fun tasks => (trial runs (fun d => (d.chance 30).1) 5 tasks).wins == alone runs 5 fun d => (d.chance 30).1
#guard [0,1,7,8,9,64,65].all fun n => [0,1,3,8,100].all fun tasks => sweep n (· * 2) tasks == (List.range n).map (· * 2) && parallel (List.range n) (· + 1) tasks == (List.range n).map (· + 1)
example (runs first tasks : Nat) (play : Dice → Bool) : (trial runs play first tasks).wins = (Array.range runs).map fun k => play (.ofSeed (first+k)) := trial_wins runs play first tasks
example (l : List Nat) (f : Nat → Nat) (tasks : Nat) : parallel l f tasks = l.map f := parallel_eq l f tasks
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
/-- A game that wins `won` of each `of_` runs, and the number of the last run that the check asks for. -/
def even (won of_ : Nat) (start count : Nat) : Rat × Nat := (((List.range count).countP fun k => (start+k)%of_ < won : Nat),count)
#guard band.holds 4000 (even 1 2) && !band.holds 4000 (even 2 5) && !band.holds 4000 (even 3 5) && !band.holds 0 (even 1 2)
-- A clear answer needs one round. Without a clear answer the last run decides, also exactly at an end.
#guard !band.holds 1000000 (fun s n => if s = 0 then (0,n) else ((n : Rat)/2,n)) && (Band.mk (1/4) 1).holds 1000000 (fun s n => if s = 0 then (n,n) else (0,n))
#guard (Band.mk (1/2) 1).holds 64 (even 1 2) && !(Band.mk (1/2) 1).holds 64 (even 15 32) && (Band.mk 0 1).holds 64 (even 0 2)
#guard band.miss (1/2) == 0 && band.miss (2/5) == 1/20 && band.miss (3/5) == 1/20

/-! Choices -/
def value : Nat → Nat → Rat := fun a c => ([[3,1],[2,2],[1,0]].getD a []).getD c 0
#guard dead [0,1,2] [0,1] value == [(2,0)]
#guard dead [0,1,2] [0,1] value 1 == []
#guard dominant [0,1,2] [0,1] value == []
#guard dominant [0,1,2] [0] value == [0]
#guard dominant [0] [0] value == [] && dominant [0,1] [] value == [] && dead [0,1] [] value == []
-- `dead` misses a choice with one tie. `outdone` finds it and ignores equal twins.
#guard outdone [0,1,2] [0,1] value == [(2,0)] && outdone [0,1] [0] (fun _ _ => 1) == [] && outdone [0,1] [] value == []
#guard let tied (a c : Nat) : Rat := if c = 0 then 1 else a; dead [0,1] [0,1] tied == [] && outdone [0,1] [0,1] tied == [(0,1)]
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
-- A set of four is worth less than two of its items, so it is no combination of its own.
#guard combos [1,2,3,4] (fun l => if l == [1,2] then 1 else if l.length == 4 then 9/10 else 0) 4 == [([1,2],1)]
-- The gain must be more than the margin above the best part, and a bad single item does not lower the sum.
#guard combos [1,2] (fun l => if l == [1] then 1/10 else if l == [2] then -1 else 15/100) == []
#guard combos [1,2] (fun l => if l == [1] then 1/10 else if l == [2] then -1 else 16/100) == [([1,2],16/100)]
#guard combos [1,2] (fun l => if l.length == 1 then (if l == [1] then 1 else -9/10) else 12/10) == []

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
-- The answer stays in the range, also if the design lies outside. The first of two equal distances counts.
#guard (knobs.take 1).map (·.fit (50,0) (fun p => p.1) 50) == [(10,10)]
#guard (knobs.take 1).map (·.fit (8,0) (fun p => p.1) (9/2)) == [(4,4)]
#guard (knobs.take 1).map (·.fit (5,0) (fun p => p.1) 7 2) == [(5,5)]
-- The value of the design counts as a candidate.
#guard (knobs.take 1).map (·.fit (7,0) (fun p => p.1) 7 1) == [(7,7)]
-- Each move changes a knob that is not at an end, and a search reaches one exact value in a wide range.
def one : List (Knob Int) := [⟨"n",id,fun _ v => v,0,1000000⟩]
#guard (List.range 200).any fun s => (mutate one 500000 (.ofSeed s)).1 == 500001
#guard (tune one 0 (fun n => ((n-123456 : Int) : Rat).abs) 60 20).1 == 123456
#guard (List.range 100).any fun s => let p := (mutate knobs (5,50) (.ofSeed s)).1; p.1 != 5 && p.2 != 50
#guard let (p,loss) := tune knobs (0,0) (fun p => ((p.1-7 : Int) : Rat).abs + ((p.2-31 : Int) : Rat).abs) 30 20; p == (7,31) && loss == 0
#guard (tune knobs (3,4) (fun _ => 1) 3 5) == ((3,4),1)
-- The search finds the same design with each number of workers.
#guard [0,1,3,8,50].all fun tasks => let loss (p : Int × Int) : Rat := ((p.1-7 : Int) : Rat).abs + ((p.2-31 : Int) : Rat).abs
  tune knobs (0,0) loss 4 9 (tasks := tasks) == tune knobs (0,0) loss 4 9
#guard (tune ([] : List (Knob Nat)) 3 (fun _ => 1) 2 2) == (3,1)
-- Different dice give different searches.
#guard (mutate knobs (5,50) (.ofSeed 1)).1 != (mutate knobs (5,50) (.ofSeed 2)).1

-- A lever must move the measure, and no other knob may move it.
#guard misplaced knobs (5,50) measure (1/10) ["a"] == ([],[])
#guard misplaced knobs (5,50) measure (1/10) ["b","c"] == (["a"],["b","c"])

/-! Offers and good sets -/
def late (x m : Nat) : Rat := if x == 2 && m == 6 then 0 else x
#guard mistimed [1,2] [0,6] late ⟨1,2⟩ == [(2,6)]
#guard mistimed [1,2] [0,6] late ⟨0,1⟩ == [(2,0)]
#guard rivals [3,5,4,1] (fun n => (n : Rat)) 1 == [5,4]
#guard rivals [2,2] (fun n => (n : Rat)) == [2,2] && rivals ([] : List Nat) (fun _ => 0) == []
#guard shared [[1,2],[2,3],[4,2]] == [2] && shared [[1,2],[3,4]] == [] && shared ([] : List (List Nat)) == []

/-! Money -/
def health : Health := {}
#guard health.check [10,12,14,16,18,20] == []
#guard health.check [10,20,40,80,160,320] == [.inflation,.snowball]
#guard health.check [10,45,50,50,50,50,50,50,50] == []
#guard health.check [10,5,0,0,0,4] == [.starvation 2]
#guard health.check [10,5,0,0,4,0] == []
#guard health.check [] == []
-- A stock that falls faster and faster is no snowball, and neither is a stock with a weak link to its gain.
#guard health.check [100,99,97,93,85,69] == []
#guard health.check [100,101,103,104,107,108,110] == []
#guard {health with link := 0}.check [100,101,103,104,107,108,110] == [.snowball]
-- A start below `least` counts as `least`. Four steps are too few.
#guard {health with link := 1}.check [1,2,5,15,36,39] == [] && {health with link := 1}.check [1,2,5,15,36,40] == [.inflation]
#guard health.check [10,20,40,80] == []
-- The stock must still grow in the last quarter.
#guard {health with link := 1}.check [10,20,40,60,80,80,80,80] == []
#guard linked [1,2,3,100] [1,2,3] (4/5) && linked [1,2,3,4] [4,3,2,1] (-1) && !linked [1,2,3,4] [4,3,2,1] 0
#guard !linked [1,1] [1,2] (4/5)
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
-- Two results with the same name are both compared.
#guard moved [⟨"a",1,0⟩] [("a",1),("a",9)] == [("a",some 1,some 9)]
example {v : Rat} (h : moved [⟨"a",1,1/2⟩] [("a",v)] = []) : (v - 1).abs ≤ 1/2 :=
  moved_within (m := ⟨"a",1,1/2⟩) h (by simp) (by simp)
-- A new result needs a mark.
#guard moved [⟨"a",1,0⟩] [("a",1),("d",5)] == [("d",none,some 5)]
#guard moved [] [("a",1)] == [("a",none,some 1)]
example {marks : List Mark} {v : Rat} (h : moved marks [("a",v)] = []) : marks.any (·.name == "a") = true :=
  moved_nil (v := v) h (by simp)
-- A sweep gives each number once and in order, also with more tasks than numbers.
#guard [0,1,7,8,9,100].all fun n => sweep n id == List.range n && sweep n id 3 == List.range n && sweep n id 0 == List.range n

end GamelibTest.BalanceLab
