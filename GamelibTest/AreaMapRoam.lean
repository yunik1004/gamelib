import Gamelib.Space.AreaMap.Roam

/-! Test the search that takes free facts at once against the full search. -/
namespace GamelibTest.AreaMapRoam
open Gamelib AreaMap

/-- One room with `n` things that have nothing to do with each other. -/
def heap (n : Nat) : AreaMap Nat Nat := {places := [0], doors := [], finds := (List.range n).map fun f => ⟨0,f,[],[]⟩}
def all (n : Nat) : Goal Nat Nat := {facts := [List.range n]}

-- The full search would visit 2^30 positions here.
#guard (heap 30).reaches? 0 (all 30) == some true
#guard (heap 30).reaches? 0 (all 31) == some false
#guard (heap 30).alwaysReaches? 0 (all 30) == some true
#guard (heap 8).walkthrough 0 (all 8).met 9 matches .found _
#guard (heap 8).softlock 0 (all 8).met 9 matches .safe _

/-- A thing that disappears in the morning. With `spare` a letter replaces it. -/
def night (spare : Bool) : AreaMap Nat String where
  places := [0,1]
  doors := both 0 1
  finds := [⟨1,"ash",[],["morning"]⟩,⟨0,"morning",[],[]⟩,⟨0,"proof",["ash","morning"],[]⟩] ++
    if spare then [⟨0,"letter",["morning"],[]⟩,⟨0,"proof",["letter"],[]⟩] else []
def proof : Goal Nat String := {facts := [["proof"]]}
#guard (night false).choices == ["morning","ash"]
#guard (night false).reaches? 0 proof == some true
#guard (night false).alwaysReaches? 0 proof == some false
#guard (night false).softlock 0 proof.met 9 matches .trapped [.take "morning"]
#guard (night true).alwaysReaches? 0 proof == some true

/-- The two rooms behind the doors hold one key each, and nobody comes back. Room by room, both keys seem in reach. -/
def split : AreaMap Nat String := {places := [0,1,2,3], doors := [⟨0,1,[],[],[]⟩,⟨0,2,[],[],[]⟩,⟨1,3,["a","b"],[],[]⟩,⟨2,3,["a","b"],[],[]⟩], finds := [⟨1,"a",[],[]⟩,⟨2,"b",[],[]⟩]}
#guard split.walkthrough 0 (·.place == 3) 9 == .unreachable
-- So a map with a door of one direction gets no answer.
#guard !split.roams
#guard split.reaches? 0 {facts := [[]], places := [3]} == none
#guard split.alwaysReaches? 0 {facts := [[]], places := [3]} == none
-- The way back must not need more than the way in.
#guard !{split with doors := [⟨0,1,[],[],[]⟩,⟨1,0,["a"],[],[]⟩]}.roams
#guard {split with doors := [⟨0,1,["a"],[],[]⟩,⟨1,0,["a"],[],[]⟩]}.roams
#guard {split with doors := [⟨0,1,[],[],["a"]⟩,⟨1,0,["a"],[],[]⟩]}.roams
-- A door that shuts, and a door that makes a choice.
#guard !{split with doors := both 0 1 [] ["a"]}.roams
#guard !{night false with doors := [⟨0,1,[],[],["morning"]⟩,⟨1,0,[],[],[]⟩]}.roams

/-- The game ends with a verdict. Then the player can no longer take the coin. -/
def court : AreaMap Nat String := {places := [0], doors := [], finds := ["right","wrong","coin"].map fun f => ⟨0,f,[],["right","wrong"]⟩}
#guard court.final == ["right","wrong"]
#guard court.alwaysReaches? 0 {facts := [["right"],["wrong"]]} == some true
#guard court.alwaysReaches? 0 {facts := [["right"]]} == some false
#guard court.reaches? 0 {facts := [["right","wrong"]]} == some false
-- The coin can be lost for good, and it is no choice. So this question gets no answer. The full search answers it.
#guard court.alwaysReaches? 0 {facts := [["coin"]]} == none
#guard court.softlock 0 (fun s => s.held.contains "coin") 9 matches .trapped _
#guard court.reaches? 0 {facts := [["coin","right"]]} == some true
#guard court.reaches? 0 {facts := [["coin"]]} ["right"] == some false

/-- Random maps with three rooms, five facts and eight finds. In every third map one fact ends the game. -/
def random (seed : Nat) : AreaMap Nat Nat × Goal Nat Nat :=
  let n (i most : Nat) : Nat := (hash (seed,i)).toNat % most
  let finds := (List.range 8).map fun i => (⟨n (10*i) 3,n (10*i+1) 5,if n (10*i+2) 2 == 0 then [n (10*i+3) 5] else [],
    (if n (10*i+4) 3 == 0 then [n (10*i+5) 5] else []) ++ if seed%3 == 0 then [4] else []⟩ : Find Nat Nat)
  let doors := both 0 1 (if n 90 2 == 0 then [n 91 5] else []) ++ both 1 2 (if n 92 2 == 0 then [n 93 5] else [])
  ({places := [0,1,2], doors, finds},{facts := [[n 94 5],[n 95 5,n 96 5]], places := if seed%2 == 0 then [] else [n 97 3]})
/-- `none` if the small search gives no answer. Otherwise the answer, if both searches agree in both questions. -/
def compare (seed : Nat) : Option (Bool × Bool × Bool) := do
  let (m,g) := random seed
  let a ← m.reaches? 0 g
  let b ← m.alwaysReaches? 0 g
  let same := a == (m.walkthrough 0 g.met 40 matches .found _) && b == (m.softlock 0 g.met 40 matches .safe _) &&
    a != (m.walkthrough 0 g.met 40 matches .unreachable) && b != (m.softlock 0 g.met 40 matches .trapped _)
  return (same,a,b)
def sample : List (Bool × Bool × Bool) := (List.range 1500).filterMap compare
#guard sample.all (·.1)
-- The sample holds many maps of each kind.
#guard 500 ≤ sample.length && 40 ≤ sample.countP (·.2.2) && 40 ≤ sample.countP (fun x => x.2.1 && !x.2.2) && 40 ≤ sample.countP (!·.2.1)

/-- The answer is a statement about every order of moves. -/
example (h : (night true).alwaysReaches? 0 proof = some true) {s : Spot Nat String} (seen : ((night true).system 0).Reachable s) :
    ∃ t, ((night true).system 0).ReachableFrom s t ∧ proof.met t = true := alwaysReaches_true h seen
end GamelibTest.AreaMapRoam
