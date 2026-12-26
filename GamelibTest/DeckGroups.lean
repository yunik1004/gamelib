import Gamelib.Core.Deck.Groups

/-! Chances for hands with several kinds of cards. Compare them with a list of all hands and with the formula for one kind. -/
namespace GamelibTest.DeckGroups
open Gamelib.Deck

def deck : List Nat := [0,0,0,1,1,2,2,2,2,2]
def sizes : List Nat := groupSizes deck [(· == 0),(· == 1)]
#guard sizes == [3,2,5]
-- A card counts for its first test only.
#guard groupSizes deck [(· < 2),(· == 1)] == [5,0,5]
/-- The share of all hands that pass the test. -/
def counted (n : Nat) (ok : List Nat → Bool) : Rat := let l := hands deck n; (l.countP fun h => ok [h.count 0,h.count 1,h.count 2] : Nat)/(l.length : Rat)
def both (c : List Nat) : Bool := 0 < c.getD 0 0 && 0 < c.getD 1 0
#guard (List.range 11).all fun n => groupChance sizes n both == counted n both
#guard (List.range 11).all fun n => ((spreads sizes n).map (·.2)).sum == (hands deck n).length
-- One kind gives the same answer as `draw`.
#guard (draw (· == 0) deck 4).map (·.probability (0 < ·)) == some (groupChance sizes 4 fun c => 0 < c.getD 0 0)
-- Two cards cannot show three, and a hand larger than the deck does not exist.
#guard groupChance sizes 1 both == 0 && groupChance sizes 10 both == 1 && groupChance sizes 11 both == 0

/-! Replacement -/
def all_ (c : List Nat) : List Nat := c
def parts (c : List Nat) : List Nat := [c.getD 0 0,c.getD 1 0,0]
-- Without a replaced card and without later draws, nothing changes.
#guard openingChance sizes 3 all_ 0 both == groupChance sizes 3 both
-- Later draws without a replacement equal a larger hand.
#guard openingChance sizes 3 all_ 2 both == groupChance sizes 5 both
#guard groupChance sizes 3 both < openingChance sizes 3 parts 0 both
-- A rule that keeps more cards than the hand has keeps the hand.
#guard openingChance sizes 3 (fun _ => [9,9,9]) 0 both == groupChance sizes 3 both
/-- Two cards, one of them good. The first card is replaced by the other one in half of the cases. -/
def small : Rat := openingChance [1,1] 1 (fun c => [c.getD 0 0,0]) 0 fun c => 0 < c.getD 0 0
#guard small == 1
end GamelibTest.DeckGroups
