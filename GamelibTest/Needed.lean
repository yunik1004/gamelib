import Gamelib.Core.Needed
import Gamelib.Verification.Disclosure.Proofs

namespace GamelibTest.Needed
open Gamelib Gamelib.Needed

/-- A door opens with the master key 1, or with 2 and 3 together. Key 4 opens nothing. -/
def door (keys : List Nat) : Bool := keys.contains 1 || keys.contains 2 && keys.contains 3

#guard smallest door [1,2,3,4] == [[1],[2,3]]
#guard vital door [1,2,3,4] == []
#guard spare door [1,2,3,4] == [4]
-- Without the master key both others are vital.
#guard smallest door [2,3,4] == [[2,3]]
#guard vital door [2,3,4] == [2,3]
-- The order of the input and repeats do not matter for the sets.
#guard smallest door [3,2,3,1,1] == [[3,2],[1]]
-- Not even all keys suffice.
#guard smallest door [2,4] == []
#guard vital door [2,4] == [2,4]
-- The goal needs nothing.
#guard smallest (fun _ : List Nat => true) [1,2] == [[]]
#guard spare (fun _ : List Nat => true) [1,2] == [1,2]
#guard smallest door [] == []

theorem door_monotone : Monotone door := by
  intro s t sub
  simp only [door,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  exact fun h => h.imp (sub 1) fun h => ⟨sub 2 h.1,sub 3 h.2⟩

example {s : List Nat} (sub : ∀ a ∈ s, a ∈ [1,2,3,4]) (yes : door s = true) : ∃ r ∈ smallest door [1,2,3,4], ∀ a ∈ r, a ∈ s :=
  smallest_complete door_monotone sub yes

/-- All sublists, for an independent count. -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (subs l).map (a :: ·) ++ subs l

/-- Three rules by chance. One of them must be complete. -/
def rule (seed : Nat) (s : List Nat) : Bool :=
  (List.range 3).any fun k => (List.range 7).all fun a => (hash (seed,k,a)).toNat % 3 != 0 || s.contains a

-- The search agrees with a test of all sublists for 300 random rules.
#guard (List.range 300).all fun seed =>
  let all := List.range 7
  let good := (subs all).filter (rule seed)
  let least := good.filter fun s => good.all fun t => t == s || !t.all s.contains
  let found := smallest (rule seed) all
  found.length == least.length && least.all found.contains
-- The random rules are not all trivial.
#guard 200 < ((List.range 300).filter fun seed => 1 < (smallest (rule seed) (List.range 7)).length).length

-- A rule that more things can break has no guarantee: here the search finds nothing, but the list `[1]` suffices.
#guard smallest (fun s : List Nat => s == [1]) [1,2] == []

/-! Clues that name a culprit. -/

inductive Clue where
  | height | hand | ticket | hat
  deriving Repr, DecidableEq

/-- Four people: tall or not, left-handed or not, with a ticket or not. Everybody owns a hat. -/
def look : Clue → Nat → Bool
  | .height, p => p < 2
  | .hand, p => p % 2 == 0
  | .ticket, p => p == 0
  | .hat, _ => true

def clues : List Clue := [.height,.hand,.ticket,.hat]
def solved := Disclosure.settles look id [0,1,2,3] 0

#guard smallest solved clues == [[.height,.hand],[.ticket]]
#guard spare solved clues == [.hat]
#guard vital solved clues == []
#guard vital solved [.height,.hand,.hat] == [.height,.hand]
example : Monotone solved := Disclosure.settles_monotone _ _ _ _ (by decide)
end GamelibTest.Needed
