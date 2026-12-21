import Gamelib.Core.Deck.Replay

namespace GamelibTest.DeckRedraw
open Gamelib.Deck

private def initial : Deal Nat := ⟨[1,2,3],[4,5,6]⟩

-- Both logs use shrinking positions. Return the selected cards after drawing.
#guard redraw? initial [1,1] [2,0] == some ⟨[1,6,4],[5,2,3]⟩
#guard redraw? initial [2,0] [1,0] == some ⟨[2,5,4],[6,3,1]⟩
#guard redraw? initial [2,1,0] [0,0,0] == some ⟨[4,5,6],[3,2,1]⟩
#guard redraw? initial [] [] == some initial
#guard redraw? (⟨[],[]⟩ : Deal Nat) [] [] == some ⟨[],[]⟩

-- Distinguish equal values by their original positions.
private def copies := [true,true,false,true].zipIdx
#guard ((deal copies [0,0]).bind fun d => redraw? d [1] [1]) ==
  some ⟨[(true,0),(true,3)],[(false,2),(true,1)]⟩

-- Invalid returns and invalid draws fail independently.
#guard redraw? initial [0,2] [0,0] == none
#guard redraw? initial [0,0] [0,2] == none
#guard redraw? initial [] [0] == none
#guard redraw? initial [0] [] == none
#guard redraw? ⟨[],[1]⟩ [0] [0] == none
#guard redraw? ⟨[1],[]⟩ [0] [0] == none
#guard redraw? ⟨[1,2],[3]⟩ [0,0] [0,0] == none

example {A : Type} (hand : Deal A) (returns draws : List Nat)
    (same : returns.length = draws.length)
    (kept : firstInvalid hand.drawn.length returns = none)
    (fresh : firstInvalid hand.remaining.length draws = none) :
    ∃ result, redraw? hand returns draws = some result ∧
      result.drawn.length = hand.drawn.length ∧
      (result.drawn ++ result.remaining).Perm (hand.drawn ++ hand.remaining) := by
  obtain ⟨result,ok⟩ := Option.isSome_iff_exists.mp
    ((redraw?_iff hand returns draws).mpr ⟨same,kept,fresh⟩)
  obtain ⟨size,_,cards⟩ := redraw?_spec ok
  exact ⟨result,ok,size,cards⟩

end GamelibTest.DeckRedraw
