import Gamelib.Core.Deck.Probability
import Gamelib.Core.Probability.Chances

/-! Damage that is revealed from the top of a shuffled deck. Each point reveals one card. A cancel card stops the damage and nothing of it counts. If the deck runs out, the used
cards become the new deck. The module gives exact chances for a deck with known contents, also over a new deck and over many attacks. -/

namespace Gamelib.Reveal
open Gamelib.Deck (binomial)

/-- Cards that count as damage and cards that cancel. The order is not known. -/
structure Pile where
  plain : Nat
  cancel : Nat
  deriving Repr, DecidableEq, Hashable, Inhabited

def Pile.size (p : Pile) : Nat := p.plain + p.cancel
def Pile.add (p q : Pile) : Pile := ⟨p.plain+q.plain,p.cancel+q.cancel⟩
/-- The share of cancel cards. A deck with a great share is called compressed. -/
def Pile.share (p : Pile) : Rat := (p.cancel : Rat)/p.size

/-- `used` is the pile that becomes the next deck. Cards in other places, for example in the hand, are in no pile. -/
structure State where
  deck : Pile
  used : Pile := ⟨0,0⟩
  deriving Repr, DecidableEq, Hashable, Inhabited

def State.size (s : State) : Nat := s.deck.size + s.used.size
def State.cancels (s : State) : Nat := s.deck.cancel + s.used.cancel

/-- The chance that `n` points of damage meet no cancel card, without a new deck in between. -/
def through (p : Pile) (n : Nat) : Rat := (binomial p.plain n : Rat)/binomial p.size n

/-- The result of one attack. After a cancel `damage` is zero. `renewed` counts the new decks, so a rule can take a penalty for each. The cards of damage that counts have left the piles. -/
structure Out where
  damage : Nat
  renewed : Nat
  state : State
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- An empty deck takes the used cards at once. The cards that this attack has revealed before are not among them. -/
def State.renew (s : State) : State × Nat := if s.deck.size = 0 ∧ 0 < s.used.size then (⟨s.used,⟨0,0⟩⟩,1) else (s,0)

/-- Reveal `left` more cards. `seen` counts the cards of this attack before. If all piles are empty, the attack ends and the revealed cards count. -/
def reveal : (left seen renewed : Nat) → State → Distribution Out
  | 0,seen,r,s => .certain ⟨seen,r,s⟩
  | n+1,seen,r,s =>
    match Distribution.ofEntries? [(true,s.deck.cancel),(false,s.deck.plain)] with
    | none => .certain ⟨seen,r,s⟩
    | some d => d.bind fun stop =>
      if stop then
        let (t,k) := State.renew ⟨{s.deck with cancel := s.deck.cancel-1},s.used⟩
        .certain ⟨0,r+k,⟨t.deck,t.used.add ⟨seen,1⟩⟩⟩
      else
        let (t,k) := State.renew ⟨{s.deck with plain := s.deck.plain-1},s.used⟩
        reveal n (seen+1) (r+k) t

/-- One attack with `n` points of damage. -/
def hit (s : State) (n : Nat) : Distribution Out := let (t,k) := s.renew; reveal n 0 k t

/-- The chance of a cancel for one attack. -/
def cancelled (s : State) (n : Nat) : Rat := (hit s n).probability (·.damage = 0)

/-- Take `n` points without a check, as a penalty. Cancel cards count as damage here. The answer holds the new state. -/
def lose (s : State) : Nat → Distribution State
  | 0 => .certain s
  | n+1 =>
    let t := s.renew.1
    match Distribution.ofEntries? [(true,t.deck.cancel),(false,t.deck.plain)] with
    | none => .certain t
    | some d => d.bind fun c => lose ⟨if c then {t.deck with cancel := t.deck.cancel-1} else {t.deck with plain := t.deck.plain-1},t.used⟩ n

/-- Several attacks on one deck, one after the other. The outcome holds the sum of the damage with `penalty` points for each new deck. The attacks are not independent: each cancel card that shows up makes the next cancel less likely. -/
def barrage (s : State) (hits : List Nat) (penalty : Nat := 1) : Chances (Nat × State) :=
  hits.foldl (init := Chances.certain (0,s)) fun c n => c.step fun (sum,s) =>
    (hit s n).bind fun o => (lose o.state (penalty*o.renewed)).map fun t => (sum + o.damage + penalty*o.renewed,t)

/-- The chances of each sum of damage. -/
def sums (s : State) (hits : List Nat) (penalty : Nat := 1) : Chances Nat := (barrage s hits penalty).map (·.1)

/-! ## A race: how many attacks until a player loses? -/

/-- A player who takes damage and passes cards through the hand. `clock` holds the damage cards of this level. -/
structure Race where
  state : State
  clock : Pile := ⟨0,0⟩
  level : Nat := 0
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- `size` cards in the clock give a level. One of them stays outside as the level card, and the others go to the used cards. -/
def Race.rise (size : Nat) (r : Race) : Race :=
  if size = 0 ∨ r.clock.size < size then r else
  -- Cancel cards come into the clock only as a penalty, so they are the oldest cards here and leave first.
  let out := min r.clock.cancel size
  ⟨{r.state with used := r.state.used.add ⟨size-1-out,out⟩},⟨r.clock.plain-(size-out),r.clock.cancel-out⟩,r.level+1⟩

/-- Take `n` points without a check. -/
def Race.pay (size : Nat) (r : Race) : Nat → Distribution Race
  | 0 => .certain r
  | n+1 => (lose r.state 1).bind fun t =>
    -- A cancel card has left the piles if their number of cancel cards is lower.
    let c := r.state.cancels - t.cancels
    Race.pay size (Race.rise size ⟨t,r.clock.add ⟨1-c,c⟩,r.level⟩) n

/-- One attack on the player. -/
def Race.hit (size penalty : Nat) (r : Race) (n : Nat) : Distribution Race :=
  (Reveal.hit r.state n).bind fun o => Race.pay size (Race.rise size ⟨o.state,r.clock.add ⟨o.damage,0⟩,r.level⟩) (penalty*o.renewed)

/-- `n` cards go from the deck through the hand to the used cards. In a real battle some of them stay on the table or in the hand. Then the deck has fewer plain cards and cancels more often. -/
def Race.flow (size penalty : Nat) (r : Race) (n : Nat) : Distribution Race :=
  match Deck.draw (fun b : Bool => b) (List.replicate r.state.deck.cancel true ++ List.replicate r.state.deck.plain false) n with
  | none => .certain r
  | some d => d.bind fun c =>
    let (t,k) := State.renew ⟨⟨r.state.deck.plain-(n-c),r.state.deck.cancel-c⟩,r.state.used⟩
    Race.pay size ⟨⟨t.deck,t.used.add ⟨n-c,c⟩⟩,r.clock,r.level⟩ (penalty*k)

/-- The chance that the player has reached the level `last`, after each turn. In turn `k` the other side makes the attacks `hits k`, and then `flow` cards go through the hand. The states of a lost player stay as they are. -/
def Race.lost (start : Race) (hits : Nat → List Nat) (flow turns : Nat) (size : Nat := 7) (last : Nat := 4) (penalty : Nat := 1) : List Rat :=
  let on (f : Race → Distribution Race) (r : Race) : Distribution Race := if last ≤ r.level then .certain ⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩,last⟩ else f r
  ((List.range turns).foldl (init := (Chances.certain start,([] : List Rat))) fun (c,out) k =>
    let c := (hits k).foldl (fun c n => c.step (on (Race.hit size penalty · n))) c
    let c := c.step (on (Race.flow size penalty · flow))
    (c,c.chance (last ≤ ·.level) :: out)).2.reverse

/-- The mean of the turn in which the event happens, if the chances after each turn are given and the last one is one. A last chance below one gives a number that is too small. -/
def meanTurn (l : List Rat) : Rat := (l.length : Rat) - l.dropLast.sum

/-! ## The short formula agrees with the process -/

private theorem absorb (n k : Nat) : binomial (n+1) (k+1) * (k+1) = (n+1) * binomial n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [binomial] at h ⊢
      omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      rw [show binomial (n+1+1) (k+1+1) = binomial (n+1) (k+1+1) + binomial (n+1) (k+1) from rfl]
      have c : binomial (n+1) (k+1) = binomial n (k+1) + binomial n k := rfl
      grind

private theorem binomial_pos {n k : Nat} (h : k ≤ n) : 0 < binomial n k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega]; decide
  | succ n ih => cases k with
    | zero => simp [binomial]
    | succ k => exact Nat.add_pos_right _ (ih (by omega))

/-- One more point multiplies the chance by the share of damage cards. -/
theorem through_succ (b c n : Nat) (h : n ≤ b + c) : through ⟨b+1,c⟩ (n+1) = ((b+1 : Nat) : Rat)/((b+1+c : Nat) : Rat) * through ⟨b,c⟩ n := by
  have x := absorb b n
  have y := absorb (b+c) n
  have p := binomial_pos h
  have q : 0 < binomial (b+c+1) (n+1) := binomial_pos (by omega)
  simp only [through,Pile.size]
  rw [show b+1+c = b+c+1 by omega]
  have x' : (binomial (b+1) (n+1) : Rat) * ((n+1 : Nat) : Rat) = ((b+1 : Nat) : Rat) * binomial b n := by exact_mod_cast x
  have y' : (binomial (b+c+1) (n+1) : Rat) * ((n+1 : Nat) : Rat) = ((b+c+1 : Nat) : Rat) * binomial (b+c) n := by exact_mod_cast y
  have p' := Rat.ne_of_gt (Rat.natCast_pos.mpr p)
  have q' := Rat.ne_of_gt (Rat.natCast_pos.mpr q)
  have m' : ((b+c+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  have k' : ((n+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  grind

private theorem through_none (c n : Nat) : through ⟨0,c⟩ (n+1) = 0 := by simp [through,binomial,Rat.div_def,Rat.zero_mul]

private theorem renew_deck (s : State) (n : Nat) (h : n ≤ s.deck.size) : n ≤ s.renew.1.deck.size ∧ through s.renew.1.deck n = through s.deck n := by
  unfold State.renew
  split
  · rename_i e
    obtain rfl : n = 0 := by omega
    exact ⟨Nat.zero_le _,by simp [through,binomial]⟩
  · exact ⟨h,rfl⟩

private theorem reveal_through (n seen r : Nat) (s : State) (h : n ≤ s.deck.size) (some_ : 0 < seen + n) :
    (reveal n seen r s).probability (fun o => decide (0 < o.damage)) = through s.deck n := by
  induction n generalizing seen r s with
  | zero =>
    have : 0 < seen := by omega
    simp only [reveal,Distribution.probability,Distribution.expectation_certain,this,through,binomial,decide_true,ite_true]
    grind
  | succ n ih =>
    obtain ⟨⟨b,c⟩,used⟩ := s
    simp only [Pile.size] at h
    have pos : 0 < Distribution.totalWeight [(true,c),(false,b)] := by simp [Distribution.totalWeight]; omega
    simp only [reveal,Distribution.ofEntries?,pos,dite_true,Distribution.probability_bind,Distribution.expectation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,Bool.false_eq_true,ite_false]
    have stop : ∀ o : Out, o.damage = 0 → (Distribution.certain o).probability (fun o => decide (0 < o.damage)) = 0 := by
      intro o h; simp [Distribution.probability,Distribution.expectation_certain,h]
    rw [stop _ rfl]
    cases b with
    | zero => rw [through_none]; simp [Rat.div_def,Rat.zero_mul,Rat.mul_zero,Rat.add_zero]
    | succ b =>
      have next := renew_deck ⟨⟨b,c⟩,used⟩ n (by simp only [Pile.size]; omega)
      simp only [Nat.add_sub_cancel]
      rw [ih _ _ _ next.1 (by omega),next.2,through_succ b c n (by omega),show c + (b+1+0) = b+1+c by omega]
      simp only [Rat.div_def]; grind

/-- As long as the deck does not run out, the process and the short formula give the same chance. -/
theorem hit_through (s : State) (n : Nat) (some_ : 0 < n) (h : n ≤ s.deck.size) : (hit s n).probability (fun o => decide (0 < o.damage)) = through s.deck n := by
  have next := renew_deck s n h
  unfold hit
  rw [show s.renew = (s.renew.1,s.renew.2) from rfl]
  exact (reveal_through n 0 _ _ next.1 (by omega)).trans next.2

end Gamelib.Reveal
