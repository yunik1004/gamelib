import Gamelib.Core.Deck.Mix

open Gamelib Deck Mix

namespace DeckMixTest

/-- A card with a sword on one end and a shield on the other one. -/
abbrev Card := Nat × Nat
def deck : Groups Card := [((3,0),2),((1,1),3),((0,2),2),((0,0),1)]
def ends (c : Card) : List (List Nat) := [[c.1,0],[0,c.2]]
/-- All hands, one for each choice of cards. -/
def each (n : Nat) : List (List Card) := Deck.hands (deck.flatMap fun (c,k) => List.replicate k c) n
/-- Every way to use the cards of a small hand, without the search of the library. -/
def able : List Card → Nat → Nat → Bool
  | [],a,b => a = 0 && b = 0
  | c :: l,a,b => able l (a-c.1) b || able l a (b-c.2)

#guard size deck == 8
#guard (Mix.hands deck 3).length < (each 3).length
#guard ((Mix.hands deck 3).map (·.2)).sum == 56
#guard ((Mix.hands deck 0).map (·.2)) == [1]
#guard Mix.hands deck 9 == []
#guard (draw? deck 8).isSome && (draw? deck 9).isNone
-- The number of cards of one kind agrees with the test for one property.
#guard (List.range 4).all fun k => chance deck 3 (fun h => ((h.lookup (1,1)).getD 0) = k) == (((Deck.draw (· == (1,1)) (deck.flatMap fun (c,k) => List.replicate k c) 3).map (·.probability (· == k))).getD 9)
-- The chance to pay for two needs agrees with a count of all hands.
#guard [(3,1),(4,0),(3,2),(1,1),(6,3)].all fun (a,b) => (List.range 5).all fun n =>
  ready deck n ends [a,b] == (((each n).countP fun h => able h a b : Nat) : Rat)/(each n).length
-- One card pays only one end.
#guard !covers ends [((1,1),1)] [1,1]
#guard covers ends [((1,1),2)] [1,1]
#guard covers ends [((3,0),1),((0,0),1)] [2,0]
#guard covers ends [] [0,0]
#guard (regroup (·.1) deck).length == 3 && size (regroup (·.1) deck) == 8
#guard chance deck 9 (fun _ => true) == 0
#guard mean deck 4 (fun h => ((h.lookup (3,0)).getD 0 : Nat)) == 1

example (n : Nat) : ((Mix.hands deck n).map (·.2)).sum = binomial 8 n := hands_total deck n

end DeckMixTest
