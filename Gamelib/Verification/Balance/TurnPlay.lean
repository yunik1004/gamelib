import Init.Data.List.Perm
import Init.Omega

/-! Bound the number of cards that a player can play in one turn, for every order and every shuffle. If no bound exists, name the cards that can
feed each other without an end. -/

namespace Gamelib

/-- What one play does to the turn. It pays `cost` and one card, then it gives energy and cards. A card with `once` leaves the game after
the play. -/
structure TurnPlay where
  cost : Nat
  gain : Nat := 0
  draw : Nat := 0
  once : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace TurnPlay

/-- The energy and the number of cards in the hand. -/
structure Pool where
  energy : Nat
  cards : Nat
  deriving Repr, DecidableEq, Inhabited

/-- One play. The draw is never short of cards, so a real turn has at most this many cards. -/
def play? (p : Pool) (t : TurnPlay) : Option Pool :=
  if t.cost ≤ p.energy ∧ 0 < p.cards then some ⟨p.energy - t.cost + t.gain,p.cards - 1 + t.draw⟩ else none

def run? : Pool → List TurnPlay → Option Pool
  | p,[] => some p
  | p,t :: l => (play? p t).bind (run? · l)

/-- The turn is worth `energy` points for each energy and `card` points for each card in the hand. -/
structure Weights where
  energy : Nat
  card : Nat
  deriving Repr, DecidableEq, Inhabited

def Weights.worth (w : Weights) (p : Pool) : Nat := w.energy*p.energy + w.card*p.cards

/-- How far a play fails to lower the worth of the turn by one point. Zero is good. -/
def Weights.lift (w : Weights) (t : TurnPlay) : Nat := (w.energy*t.gain + w.card*t.draw + 1) - (w.energy*t.cost + w.card)

theorem run_bound (w : Weights) {p q : Pool} {l : List TurnPlay} (h : run? p l = some q) :
    l.length + w.worth q ≤ w.worth p + (l.map w.lift).sum := by
  induction l generalizing p with
  | nil => cases h; simp
  | cons t l ih =>
    simp only [run?,Option.bind_eq_some_iff] at h
    obtain ⟨r,step,rest⟩ := h
    have tail := ih rest
    unfold play? at step
    split at step
    · rename_i can
      cases step
      obtain ⟨paid,card⟩ := can
      obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le paid
      obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p.cards from card)
      have a : p.energy - t.cost = e := by omega
      have b : p.cards - 1 = c := by omega
      simp only [Weights.worth,a,b,Nat.mul_add] at tail
      simp only [List.length_cons,List.map_cons,List.sum_cons,Weights.worth,he,hc,Nat.mul_add,Nat.mul_one,Weights.lift] at tail ⊢
      omega
    · cases step

/-- The most plays of a turn that starts with `p`, if each card without `once` lowers the worth. `deck` holds all cards of the player. -/
def Weights.most (w : Weights) (p : Pool) (deck : List TurnPlay) : Option Nat :=
  if deck.all fun t => t.once || w.lift t = 0 then some (w.worth p + ((deck.filter (·.once)).map w.lift).sum) else none

private theorem sum_split (f : TurnPlay → Nat) (l : List TurnPlay) :
    (l.map f).sum = ((l.filter (·.once)).map f).sum + ((l.filter (!·.once)).map f).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => cases h : t.once <;> simp [h,ih] <;> omega

/-- No order of plays and no shuffle passes the bound. Each play uses a card of the deck, and `left` holds the cards with `once` that the
player did not play. -/
theorem most_sound {w : Weights} {p q : Pool} {deck l left : List TurnPlay} {n : Nat} (h : w.most p deck = some n)
    (owned : ∀ t ∈ l, t ∈ deck) (single : (l.filter (·.once) ++ left).Perm (deck.filter (·.once))) (run : run? p l = some q) :
    l.length ≤ n := by
  unfold Weights.most at h
  split at h
  · rename_i ok
    cases h
    have zero : ((l.filter (!·.once)).map w.lift).sum = 0 := by
      apply Nat.le_zero.mp
      have : ∀ m : List TurnPlay, (∀ t ∈ m, w.lift t = 0) → (m.map w.lift).sum ≤ 0 := by
        intro m
        induction m with
        | nil => simp
        | cons t m ih => intro all; have := all t (by simp); have := ih fun t mem => all t (by simp [mem]); simp; omega
      apply this
      intro t mem
      obtain ⟨mem,free⟩ := List.mem_filter.mp mem
      have := List.all_eq_true.mp ok t (owned t mem)
      simp at this free
      simpa [free] using this
    have once := (single.map w.lift).sum_nat
    simp only [List.map_append,List.sum_append] at once
    have := run_bound w run
    have := sum_split w.lift l
    omega
  · cases h

/-- Search for the weights with the smallest bound. Each weight goes from zero to `size`. The answer is `none` if no such weights bound the turn. -/
def bound? (p : Pool) (deck : List TurnPlay) (size : Nat := 12) : Option (Weights × Nat) :=
  let all := (List.range (size+1)).flatMap fun a => (List.range (size+1)).filterMap fun b => let w : Weights := ⟨a,b⟩; (w.most p deck).map (w,·)
  all.foldl (fun best x => match best with | some b => if x.2 < b.2 then some x else best | none => some x) none

/-- Cards without `once` that return all their energy and all their cards, with the number of plays of each. Two kinds are enough for any such loop, because only
two resources count. A loop with more than `copies` plays of one card stays unseen. The loop is a suspect: a real deck must also draw these cards again. -/
def loops {A : Type} (cards : List (A × TurnPlay)) (copies : Nat := 6) : List (List (A × Nat)) :=
  let net (t : TurnPlay) (n : Nat) : Int × Int := (n*((t.gain : Int) - t.cost),n*((t.draw : Int) - 1))
  let free := cards.filter (!·.2.once)
  let ones := free.filter fun (_,t) => t.cost ≤ t.gain && 1 ≤ t.draw
  let rest := (free.filter fun (_,t) => !(t.cost ≤ t.gain && 1 ≤ t.draw)).zipIdx
  ones.map (fun (a,_) => [(a,1)]) ++
  rest.flatMap fun ((a,s),i) => rest.filterMap fun ((b,t),j) =>
    if j ≤ i then none else
    let counts := (List.range copies).flatMap fun x => (List.range copies).map fun y => (x+1,y+1)
    (counts.find? fun (x,y) => 0 ≤ (net s x).1 + (net t y).1 && 0 ≤ (net s x).2 + (net t y).2).map fun (x,y) => [(a,x),(b,y)]

end TurnPlay
end Gamelib
