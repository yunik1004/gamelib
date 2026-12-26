import Gamelib.Core.Deck.Probability

/-! Exact chances for hands from a deck with several kinds of cards. `Deck.draw` counts the matches of one test. A hand that needs two different things at the same
time, for example three swords and a star, needs the kinds together. This module lists each hand once by its number of cards of each kind, and not once for each choice of cards. -/

namespace Gamelib.Deck.Mix
variable {A B : Type}

/-- Kinds of cards with the number of copies in the deck. -/
abbrev Groups (A : Type) := List (A × Nat)

def size (g : Groups A) : Nat := (g.map (·.2)).sum

/-- All hands of `n` cards as numbers for each kind, with the number of ways to draw each hand. -/
def hands : Groups A → Nat → List (Groups A × Nat)
  | [],0 => [([],1)]
  | [],_+1 => []
  | (a,m) :: rest,n => (List.range (min m n + 1)).flatMap fun k => (hands rest (n-k)).map fun h => ((a,k) :: h.1,binomial m k * h.2)

private theorem split (m r n : Nat) : ((List.range (n+1)).map fun k => binomial m k * binomial r (n-k)).sum = binomial (m+r) n := by
  have h := weights_sum (fun b : Bool => b) (List.replicate m true ++ List.replicate r false) n
  rw [hands_length] at h
  simp only [weights,List.map_map,Function.comp_def,List.length_append,List.length_replicate] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [ways_eq_binomial _ _ (by have := List.mem_range.mp hk; omega)]
  simp [List.countP_append,List.countP_replicate]

private theorem binomial_over {n k : Nat} (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ => rfl
  | succ n ih => cases k with | zero => omega | succ k => simp [binomial,ih (show n < k by omega),ih (show n < k+1 by omega)]

private theorem cut (f : Nat → Nat) (a b : Nat) (h : a ≤ b) (zero : ∀ k, a ≤ k → k < b → f k = 0) : ((List.range a).map f).sum = ((List.range b).map f).sum := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    · rw [ih (by omega) (fun k x y => zero k x (by omega)),List.range_succ,List.map_append,List.sum_append]; simp [zero b (by omega) (by omega)]

/-- The hands of a mix count each choice of `n` cards from the deck exactly once. -/
theorem hands_total (g : Groups A) (n : Nat) : ((hands g n).map (·.2)).sum = binomial (size g) n := by
  induction g generalizing n with
  | nil => cases n <;> simp [hands,size,binomial]
  | cons x g ih =>
    obtain ⟨a,m⟩ := x
    have one (k : Nat) : (((hands g (n-k)).map fun h => ((a,k) :: h.1,binomial m k * h.2)).map (·.2)).sum = binomial m k * binomial (size g) (n-k) := by
      rw [← ih,List.map_map]
      induction hands g (n-k) with
      | nil => simp
      | cons y l ih => simp only [List.map_cons,List.sum_cons,Function.comp_def] at ih ⊢; rw [ih,Nat.mul_add]
    have all : ∀ l : List Nat, ((l.flatMap fun k => (hands g (n-k)).map fun h => ((a,k) :: h.1,binomial m k * h.2)).map (·.2)).sum =
        (l.map fun k => binomial m k * binomial (size g) (n-k)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,one,List.map_cons,List.sum_cons]
    rw [hands,all,cut _ (min m n + 1) (n+1) (by omega)]
    · rw [split,size,size,List.map_cons,List.sum_cons]
    · intro k hk below
      simp [binomial_over (show m < k by omega)]

/-- The uniform draw of `n` cards. The answer is `none` if the deck has fewer cards. -/
def draw? (g : Groups A) (n : Nat) : Option (Distribution (Groups A)) := Distribution.ofEntries? (hands g n)

/-- The chance that a hand of `n` cards passes a test. A deck with fewer than `n` cards gives zero. -/
def chance (g : Groups A) (n : Nat) (test : Groups A → Bool) : Rat :=
  ((hands g n).foldl (fun s h => if test h.1 then s + h.2 else s) 0 : Nat)/(binomial (size g) n : Rat)

/-- The mean of a value over all hands of `n` cards. -/
def mean (g : Groups A) (n : Nat) (value : Groups A → Rat) : Rat :=
  (hands g n).foldl (fun s h => s + value h.1 * h.2) 0/(binomial (size g) n : Rat)

/-- Put kinds together that are equal for a question. A deck with fewer kinds has far fewer different hands. Then ask the question about the new kinds. -/
def regroup [BEq B] (view : A → B) (g : Groups A) : Groups B :=
  g.foldl (fun out (a,n) => let b := view a; match out.findIdx? (·.1 == b) with
    | some i => out.modify i fun (b,m) => (b,m+n)
    | none => out ++ [(b,n)]) []

/-- Can the cards of the hand reach every number in `need`? `offers` lists the ways to use one card, each with one number for each entry of `need`. Each card is used in one way.
More than the need is allowed. Example: a card with a sword of 2 on one end and a shield of 1 on the other end offers `[[2,0],[0,1]]` for the need of swords and shields. -/
def covers (offers : A → List (List Nat)) (hand : Groups A) (need : List Nat) : Bool :=
  (hand.foldl (init := [need]) fun left (a,n) =>
    let ways := (offers a).filter (·.any (0 < ·))
    if ways.isEmpty then left else
    (List.range n).foldl (fun left _ => (left.flatMap fun l => ways.map fun w => List.zipWith (· - ·) l (w ++ List.replicate l.length 0)).eraseDups) left).any (·.all (· = 0))

/-- The chance that `n` cards reach the need. The deck is grouped by the offers first, so a big deck needs little time. -/
def ready (g : Groups A) (n : Nat) (offers : A → List (List Nat)) (need : List Nat) : Rat :=
  chance (regroup offers g) n fun h => covers id h need

end Gamelib.Deck.Mix
