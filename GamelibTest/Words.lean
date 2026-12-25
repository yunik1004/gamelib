import Gamelib.Core.Words

open Gamelib

#guard Words.of [1,2] 2 == [[1,1],[1,2],[2,1],[2,2]]
#guard Words.of [1,2] 0 == [[]] && Words.of ([] : List Nat) 0 == [[]] && Words.of ([] : List Nat) 2 == []
#guard Words.of [1,1] 2 == List.replicate 4 [1,1]
#guard Words.upTo [1,2] 2 == [[],[1],[2],[1,1],[1,2],[2,1],[2,2]]
#guard Words.upTo ([] : List Nat) 3 == [[]]
#guard (Words.of (List.range 4) 6).length == 4096

-- A check of all short inputs is a proof about every short input.
example : ∀ xs : List Bool, xs.length ≤ 3 → (xs ++ xs).length % 2 = 0 := by
  have all : (Words.upTo [false,true] 3).all fun xs => (xs ++ xs).length % 2 = 0 := by decide
  intro xs short
  simpa using List.all_eq_true.mp all xs (Words.mem_upTo.mpr ⟨short,fun x _ => by cases x <;> simp⟩)
