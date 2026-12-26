import Gamelib.Core.Deck.Reveal

open Gamelib Reveal

namespace RevealTest

/-- The outcomes with a chance above zero. -/
def real (d : Distribution A) : List A := (d.entries.filter (0 < ·.2)).map (·.1)

def small : State := ⟨⟨3,1⟩,⟨2,2⟩⟩
#guard through ⟨42,8⟩ 1 == 21/25
#guard through ⟨42,8⟩ 0 == 1
#guard through ⟨3,1⟩ 4 == 0
#guard through ⟨3,0⟩ 3 == 1
#guard (Pile.share ⟨17,8⟩) == 8/25
-- An attack that does not empty the deck.
#guard cancelled small 2 == 1 - through small.deck 2
#guard (hit small 2).probability (fun o => o.damage == 2 && o.state == ⟨⟨1,1⟩,⟨2,2⟩⟩) == 1/2
-- After a cancel all revealed cards are used cards.
#guard (hit small 2).probability (fun o => o.damage == 0 && o.state == ⟨⟨2,0⟩,⟨3,3⟩⟩) == 1/4
-- The last card gives a new deck at once, without the revealed cards.
#guard real (hit ⟨⟨1,0⟩,⟨0,4⟩⟩ 1) == [⟨1,1,⟨⟨0,4⟩,⟨0,0⟩⟩⟩]
#guard cancelled ⟨⟨1,0⟩,⟨0,4⟩⟩ 2 == 1
#guard cancelled ⟨⟨1,0⟩,⟨4,0⟩⟩ 3 == 0
-- If all cards are out, the attack stops and the revealed cards count.
#guard (real (hit ⟨⟨2,0⟩,⟨0,0⟩⟩ 5)).map (·.damage) == [2]
#guard (real (hit ⟨⟨0,0⟩,⟨0,0⟩⟩ 2)).map (·.damage) == [0]

/-- All orders of a deck, for a check without the formula. A true entry cancels. -/
def orders : List Bool → List (List Bool)
  | [] => [[]]
  | l => (List.range l.length).attach.flatMap fun ⟨i,_h⟩ => (orders (l.eraseIdx i)).map ((l.getD i false) :: ·)
termination_by l => l.length
decreasing_by have := List.mem_range.mp _h; rw [List.length_eraseIdx_of_lt this]; omega
#guard (orders [true,true,false,false,false]).length == 120
#guard [1,2,3].all fun n => through ⟨3,2⟩ n == (((orders [true,true,false,false,false]).countP fun l => (l.take n).all (!·) : Nat) : Rat)/120
-- Two attacks one after the other on the same orders: two points and then one point.
def two (l : List Bool) : Nat := match l.findIdx? id with
  | some 0 => match l.drop 1 with | false :: _ => 1 | _ => 0
  | some 1 => match l.drop 2 with | false :: _ => 1 | _ => 0
  | some 2 => 2
  | _ => 3
#guard [0,1,2,3].all fun k => (sums ⟨⟨3,2⟩,⟨0,0⟩⟩ [2,1]).chance (· = k) == (((orders [true,true,false,false,false]).countP fun l => two l = k : Nat) : Rat)/120
#guard (sums ⟨⟨3,2⟩,⟨0,0⟩⟩ []).chance (· = 0) == 1

/-! A penalty is never cancelled, and it can take a cancel card. -/
#guard real (lose ⟨⟨0,1⟩,⟨5,0⟩⟩ 1) == [⟨⟨0,0⟩,⟨5,0⟩⟩]
#guard ((sums ⟨⟨1,0⟩,⟨9,0⟩⟩ [1] 1).chance (· = 2),(sums ⟨⟨1,0⟩,⟨9,0⟩⟩ [1] 0).chance (· = 1)) == (1,1)

/-! The race. -/
def fresh : Race := ⟨⟨⟨20,0⟩,⟨0,0⟩⟩,⟨0,0⟩,0⟩
#guard Race.lost fresh (fun _ => [3]) 0 4 (size := 3) (last := 2) == [0,1,1,1]
#guard (fresh.rise 0) == fresh
#guard Race.rise 3 ⟨⟨⟨5,0⟩,⟨0,0⟩⟩,⟨3,1⟩,0⟩ == ⟨⟨⟨5,0⟩,⟨1,1⟩⟩,⟨1,0⟩,1⟩
#guard (Race.lost ⟨⟨⟨9,3⟩,⟨0,0⟩⟩,⟨0,0⟩,0⟩ (fun _ => [2]) 1 5 (size := 3) (last := 1)).all fun p => 0 ≤ p && p ≤ 1
-- The second and the third cancel card lower the chance to lose in four turns in this example.
#guard ((List.range 4).map fun c => (Race.lost ⟨⟨⟨12-c,c⟩,⟨0,0⟩⟩,⟨0,0⟩,0⟩ (fun _ => [2]) 1 4 (size := 3) (last := 2)).getD 3 0) == [1,1,7/11,17/55]
#guard meanTurn [0,1/2,1] == 5/2
#guard meanTurn [1] == 1

example (s : State) (n : Nat) (pos : 0 < n) (h : n ≤ s.deck.size) : (hit s n).probability (fun o => decide (0 < o.damage)) = through s.deck n := hit_through s n pos h

end RevealTest
