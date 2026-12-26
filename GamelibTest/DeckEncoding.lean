import Gamelib.Core.Deck.Encoding
import Gamelib.Core.Words

namespace GamelibTest.DeckEncoding
open Gamelib.Deck

#guard ticketsFor ([] : List Nat) [] == some []
#guard ticketsFor [3,1,3,2] [3,3,1] == some [0,1,0]
#guard ticketsFor [3,1,3,2] [3,3,3] == none
#guard ticketsFor [1,2] [4] == none

private structure Card where
  id : Nat
  deriving DecidableEq

private instance : Hashable Card where
  hash _ := 0

#guard ticketsFor ([⟨1⟩,⟨2⟩,⟨1⟩] : List Card) [⟨2⟩,⟨1⟩] == some [1,0]
#guard ticketsFor ([⟨1⟩,⟨2⟩] : List Card) [⟨2⟩,⟨2⟩] == none

private def wordsUpTo : Nat → List (List Bool) := Gamelib.Words.upTo [false,true]

-- Nine draws from the front select the hash table and leave the short request as it was.
private def front := List.replicate 9 true

#guard (wordsUpTo 5).all fun xs => (wordsUpTo 6).all fun wanted =>
  ticketsFor (front ++ xs) (front ++ wanted) ==
    (ticketsFor xs wanted).map (List.replicate 9 0 ++ ·)

#guard let xs := List.range 100000
       ticketsFor xs xs.reverse == some xs.reverse

end GamelibTest.DeckEncoding
