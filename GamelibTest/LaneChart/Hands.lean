import Gamelib.Interaction.LaneChart.Rating

namespace GamelibTest.LaneChart.Hands
open Gamelib LaneChart

def screen : Screen := {name := "test",first := 100,pitch := 200,fall := 600}
def left : Finger := {name := "left",root := (-50,0),low := 0,high := 900}
def right : Finger := {name := "right",root := (1450,0),low := 500,high := 1400}
def hands : Hands := {name := "thumbs",fingers := [left,right],speed := 500,glide := 400,again := 100,flick := 50}
def hit (row start lane : Nat) (path : List (Nat × Nat) := []) (flick : Bool := false) : Hit := ⟨row,start,lane,path,flick⟩
def ok (l : List Hit) (h : Hands := hands) : Bool := (plan? h screen l).isSome

/-! One finger: reach, repeats, ways, flicks and slides at their limits. -/
def one : Hands := {hands with fingers := [left]}
#guard ok [hit 0 0 4] one && !ok [hit 0 0 5] one
#guard ok [hit 0 0 0,hit 1 100 0] one && !ok [hit 0 0 0,hit 1 99 0] one
-- Twenty millimeters at 500 millimeters per second need 40 ms, and 60 millimeters need 120 ms.
#guard ok [hit 0 0 0,hit 1 100 1] one && ok [hit 0 0 0,hit 1 120 3] one && !ok [hit 0 0 0,hit 1 119 3] one
#guard ok [hit 0 0 0 [] true,hit 1 150 0] one && !ok [hit 0 0 0 [] true,hit 1 149 0] one
#guard ok [hit 0 0 0 [(100,2)]] one && !ok [hit 0 0 0 [(99,2)]] one
#guard !ok [hit 0 0 0 [(500,0)],hit 1 300 3] one && ok [hit 0 0 0 [(500,0)],hit 1 620 3] one

/-! Two thumbs: chords, a busy thumb, crossed hands and three notes at once. -/
#guard ok [hit 0 0 0,hit 1 0 6] && ok [hit 0 0 2,hit 1 0 3] && !ok [hit 0 0 0,hit 1 0 3,hit 2 0 6]
-- The left thumb cannot reach lane 6, and the right one is busy there.
#guard !ok [hit 0 0 6 [(1000,6)],hit 1 500 5]
-- The left thumb holds lane 4, and the right thumb of this pair reaches only the lanes before it. It passes only with `cross`.
def crossing : Hands := {hands with cross := 300}
#guard (plan? {crossing with fingers := [left,{right with low := 0,high := 700}]} screen [hit 0 0 4 [(1000,4)],hit 1 500 3]).map (·.fingers) == some [0,1]
#guard plan? {crossing with cross := 0,fingers := [left,{right with low := 0,high := 700}]} screen [hit 0 0 4 [(1000,4)],hit 1 500 3] == none
-- Two slides that end on one lane collide.
#guard !ok [hit 0 0 2 [(1000,3)],hit 1 0 4 [(1000,3)]]
#guard stuck? hands screen [hit 0 0 0,hit 1 0 6,hit 2 50 3,hit 3 900 0] == some 2
#guard stuck? hands screen [] == none && (plan? hands screen []).map (·.total) == some 0

/-! Compare the search with all assignments on 4096 charts of four notes. -/
def brute (h : Hands) (p : Posture) : List Hit → List Nat
  | [] => [0]
  | n :: l => (h.moves screen n p).flatMap fun (_,q,c) => (brute h q l).map (· + c)
def some_ : List (List Hit) := (List.range 4096).map fun k =>
  (List.range 4).map fun i => let d := (k/8^i)%8; hit i (i*110) (d%4*2) (if d < 4 then [] else [(i*110+100,d%4*2)])
#guard some_.all fun l => (plan? hands screen l).map (·.total) == (brute hands hands.ready l).min?
#guard some_.any (fun l => !ok l) && some_.any ok

/-- A plan is the best one for charts of any length. -/
example {l : List Hit} {p : Plan} (h : plan? hands screen l = some p) :
    ∃ w total, hands.Allows screen l w total ∧ p = ⟨w.map (·.1),w.map (·.2)⟩ ∧ ∀ l' t, hands.Allows screen l l' t → total ≤ t := plan?_least h

/-! The hardest second and notes under a hand. -/
#guard peak [] == (0,0) && peak [(0,1),(999,2),(1000,4)] == (999,6) && peak [(0,9),(5000,1)] == (0,9)
#guard under (0,0) (100,0) (50,20) 20 && !under (0,0) (100,0) (50,21) 20 && under (0,0) (100,0) (120,0) 20 && !under (0,0) (100,0) (121,0) 20
#guard under (0,0) (0,0) (0,5) 5
/-- The left thumb comes from above and holds lane 3. The next note falls behind it on lane 1. -/
def behind : List Hit := [hit 0 0 3 [(2000,3)],hit 1 2200 1]
def above : Hands := {hands with fingers := [{left with root := (-50,400)},{right with low := 800}]}
#guard ((plan? above screen behind).map fun p => (p.hidden above screen behind 1000 700).map (·.1)) == some [1]
#guard ((plan? hands screen behind).map fun p => (p.hidden hands screen behind 1000 700).map (·.1)) == some []

/-! Difficulty. -/
def song : Song := {name := "test",bpm := 60,sections := [⟨"a",32,2,[0]⟩],preview := (0,4)}
def tap (b : Rat) (l : Nat) : Note := {beat := b,lane := l}
def chart (name : String) (notes : List Note) : Chart := {song,name,level := 1,notes}
def names (c : Chart) : List (Rat × Pattern) := c.patterns
#guard names (chart "a" [tap 0 0,tap 0 3,tap (1/2) 3,tap (3/4) 1]) == [(0,.chord),(1/2,.eighth),(1/2,.repeated),(3/4,.sixteenth)]
#guard names (chart "b" [tap 0 0,tap (1/3) 2,tap 1 0]) == [(1/3,.triplet)]
#guard (names (chart "c" [tap 0 0,tap (1/2) 1,tap 1 2,tap (3/2) 3])).contains (3/2,.stairs)
#guard !(names (chart "c" [tap 0 0,tap 1 1,tap 2 2,tap 3 3])).any (·.2 = .stairs)
#guard names (chart "d" [{beat := 0,lane := 0,path := [(2,0)]},tap 1 4,tap 2 4]) == [(0,.hold),(1,.busy)]
#guard tangled [chart "a" [{beat := 0,lane := 0,path := [(2,0)]},tap 1 4]] == [("test a",.hold,.busy)]
#guard tangled [chart "a" [{beat := 0,lane := 0,path := [(2,0)]}],chart "b" [{beat := 0,lane := 0,path := [(2,0)]},tap 1 4]] == []
#guard (chart "e" [tap 0 0,tap 1 0,tap 2 0,tap (5/2) 0,tap (5/2) 4,tap (11/4) 0]).reading == [0,0,0,4,3,6]
#guard climbOf [] == 0 && climbOf [(0,10)] == 10 && climbOf [(0,10),(1000,2),(2000,2),(3000,2)] == 17/2
#guard calm [(0,9),(1000,1),(2500,1),(3000,9)] 2 2 == [(1,2)] && calm [(0,9),(1000,1),(2500,1),(3000,9)] 2 3 == [] && calm [(0,1)] 2 1 == [(0,1)]
def entry (n : String) (level : Nat) (total : Rat) : Entry := ⟨n,level,total⟩
#guard (⟨10,5⟩ : Scale).mislabeled [entry "a" 1 15,entry "b" 2 26,entry "c" 2 25] == [("b",16/5)]
#guard inverted [entry "a" 1 30,entry "b" 2 20,entry "c" 2 40] == [("a","b")] && inverted [entry "a" 1 30,entry "b" 2 20] (3/2) == []
#guard gaps [entry "c" 1 40,entry "a" 1 10,entry "b" 1 14] 2 == [("b","c")] && gaps [entry "a" 1 10,entry "b" 1 20] 2 == []
end GamelibTest.LaneChart.Hands
