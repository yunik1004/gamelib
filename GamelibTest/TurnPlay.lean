import Gamelib.Verification.Balance.TurnPlay

/-! Limits for the plays of a turn, exact ends and cards that feed themselves. -/
namespace GamelibTest.TurnPlay
open Gamelib Gamelib.TurnPlay

def strike : TurnPlay := {cost := 1}
def rope : TurnPlay := {cost := 0,draw := 1}
def look : TurnPlay := {cost := 1,draw := 2}
def breath : TurnPlay := {cost := 0,gain := 1}
def flash : TurnPlay := {cost := 0,gain := 2,once := true}

#guard run? ⟨1,1⟩ [strike] == some ⟨0,0⟩
#guard run? ⟨0,1⟩ [strike] == none && run? ⟨1,0⟩ [strike] == none && run? ⟨3,1⟩ [strike,strike] == none
#guard run? ⟨0,1⟩ (List.replicate 100 rope) == some ⟨0,1⟩

/-! Bounds. A card that returns itself has none. -/
#guard (bound? ⟨3,5⟩ [strike,strike]).map (·.2) == some 3
#guard (bound? ⟨3,5⟩ [strike,look]).isSome && (bound? ⟨3,5⟩ [strike,rope]).isNone && (bound? ⟨3,5⟩ [breath]).isSome && (bound? ⟨3,5⟩ [look,breath]).isNone
#guard bound? ⟨3,5⟩ [] == some (⟨0,0⟩,0)
#guard (Weights.most ⟨1,0⟩ ⟨3,5⟩ [flash,strike]) == some 6 && Weights.most ⟨0,0⟩ ⟨3,5⟩ [strike] == none
-- The bound for a card with `once` grows with the copies in the deck.
#guard (bound? ⟨3,9⟩ [strike,flash]).map (·.2) == some 6 && (bound? ⟨3,9⟩ [strike,flash,flash]).map (·.2) == some 9
-- With few cards in the hand and no draw, the hand is the limit.
#guard (bound? ⟨3,5⟩ [strike,flash,flash]).map (·.2) == some 5

/-! Loops -/
#guard loops [("strike",strike),("rope",rope)] == [[("rope",1)]]
#guard loops [("look",look),("breath",breath)] == [[("look",1),("breath",1)]]
#guard loops [("strike",strike),("look",look),("flash",flash)] == []
-- One play that gives two needs two copies of its partner. A limit of one copy misses the loop.
def deep : TurnPlay := {cost := 2,draw := 3}
#guard loops [("deep",deep),("breath",breath)] == [[("deep",1),("breath",2)]] && loops [("deep",deep),("breath",breath)] 1 == []

/-- No order of these cards passes three plays with three energy. -/
example (l : List TurnPlay) (q : Pool) (cards : ∀ t ∈ l, t = strike) (run : run? ⟨3,5⟩ l = some q) : l.length ≤ 3 := by
  have none_ : l.filter (·.once) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem; rw [cards t mem]; decide
  exact most_sound (w := ⟨1,0⟩) (deck := [strike]) (left := []) (by decide) (fun t mem => by simp [cards t mem]) (by rw [none_]; decide) run
end GamelibTest.TurnPlay
