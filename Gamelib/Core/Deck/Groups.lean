import Gamelib.Core.Deck.Probability

/-! Exact chances for hands with several kinds of cards at once, such as both parts of a combination, and for a hand after some cards were replaced. `Deck.draw` counts one kind only. -/

namespace Gamelib.Deck

/-- The number of cards of each group. A card belongs to the first test that it passes, and the last number counts the cards without a group. -/
def groupSizes {A : Type} (deck : List A) (tests : List (A → Bool)) : List Nat :=
  let place (a : A) := (tests.findIdx? (· a)).getD tests.length
  let l := deck.map place
  (List.range (tests.length+1)).map l.count

/-- All hands of `n` cards as numbers for each group, with the ways to draw them. The sizes cover the whole deck. -/
def spreads : List Nat → Nat → List (List Nat × Nat)
  | [],0 => [([],1)]
  | [],_+1 => []
  | s :: rest,n => (List.range (min s n + 1)).flatMap fun k => (spreads rest (n-k)).map fun (c,w) => (k :: c,binomial s k * w)

/-- Each listed hand has `n` cards. -/
theorem spreads_sum {sizes : List Nat} {n w : Nat} {c : List Nat} (h : (c,w) ∈ spreads sizes n) : c.sum = n := by
  induction sizes generalizing n c w with
  | nil => cases n <;> simp [spreads] at h; simp [h.1]
  | cons s rest ih =>
    simp only [spreads,List.mem_flatMap,List.mem_range,List.mem_map,Prod.exists,Prod.mk.injEq] at h
    obtain ⟨k,hk,c',w',mem,rfl,_⟩ := h
    have := ih mem
    simp only [List.sum_cons]
    omega

private def mean (l : List (Rat × Nat)) : Rat :=
  let all := (l.map (·.2)).sum
  if all = 0 then 0 else (l.map fun (x,w) => x*w).sum/all

/-- The chance that a hand of `n` cards passes the test. The test reads the number of cards of each group. More cards than the deck holds give zero. -/
def groupChance (sizes : List Nat) (n : Nat) (ok : List Nat → Bool) : Rat := mean ((spreads sizes n).map fun (c,w) => (if ok c then 1 else 0,w))

private def less (a b : List Nat) : List Nat := List.zipWith (·-·) a b
private def plus (a b : List Nat) : List Nat := List.zipWith (·+·) a b

/-- The chance after a replacement of cards and `later` more draws. `keep` gives the cards that stay, from the first hand, and never more than the hand has. New cards come from the rest of the deck,
and only then the refused cards return. -/
def openingChance (sizes : List Nat) (n : Nat) (keep : List Nat → List Nat) (later : Nat) (ok : List Nat → Bool) : Rat :=
  mean ((spreads sizes n).map fun (c,w) =>
    let stay := List.zipWith min (keep c) c
    (mean ((spreads (less sizes c) (n-stay.sum)).map fun (e,v) =>
      let hand := plus stay e
      (if later = 0 then (if ok hand then 1 else 0) else groupChance (less sizes hand) later fun x => ok (plus hand x),v)),w))

end Gamelib.Deck
