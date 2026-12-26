/-! Give points for the places of several rounds. Find when a match is decided, who can still win and how often a player comes back. -/

namespace Gamelib

/-- A match of `rounds` rounds. `places` holds the points of the first, the second and each later place. A place without an entry gives nothing.
The last round gives `boost` times these points. With `goal` the match also ends when one player alone leads with at least this number of points.
With `countback` the better place in the last round decides between players with equal points, then the place in the round before it. -/
structure PointMatch where
  places : List Nat
  rounds : Nat
  boost : Nat := 1
  goal : Option Nat := none
  countback : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace PointMatch
variable (m : PointMatch)

/-- The places of all players in one round. Zero is the first place. Players with a tie have the same place. -/
abbrev Row := List Nat

def points (place : Nat) : Nat := m.places.getD place 0

/-- The most points of one round. -/
def top : Nat := m.places.foldl max 0

/-- The factor of round `k`, counted from zero. -/
def weight (k : Nat) : Nat := if k + 1 = m.rounds then m.boost else 1

/-- The points of player `i` from rounds that begin with round `k`. A round without a place for the player gives nothing. -/
def tally : Nat → List Row → Nat → Nat
  | _,[],_ => 0
  | k,r :: rows,i => m.weight k * (r[i]?).elim 0 m.points + tally (k+1) rows i

/-- The points of player `i` after the first rounds. -/
def total (rows : List Row) (i : Nat) : Nat := m.tally 0 rows i

/-- The most points of `n` rounds that begin with round `k`. -/
def most : Nat → Nat → Nat
  | _,0 => 0
  | k,n+1 => m.weight k * m.top + most (k+1) n

/-- The most points that one player can still get after these rounds. -/
def rest (rows : List Row) : Nat := m.most rows.length (m.rounds - rows.length)

/-- All players with the most points. -/
def leaders (players : Nat) (rows : List Row) : List Nat :=
  let all := (List.range players).map (m.total rows)
  (List.range players).filter fun i => all.all (· ≤ m.total rows i)

/-- The only leader. -/
def leader? (players : Nat) (rows : List Row) : Option Nat := match m.leaders players rows with | [i] => some i | _ => none

/-- The winner of a finished match: the only leader, or with `countback` the leader with the better place in the latest round that separates the leaders. -/
def champion? (players : Nat) (rows : List Row) : Option Nat :=
  let first := m.leaders players rows
  let left := if !m.countback then first else rows.reverse.foldl (init := first) fun l r =>
    let place (i : Nat) := (r[i]?).getD players
    let best := (l.map place).foldl min players
    l.filter (place · = best)
  match left with | [i] => some i | _ => none

/-- Player `i` is ahead of everybody else, whatever happens in the rounds that are left. -/
def settled (players : Nat) (rows : List Row) (i : Nat) : Bool :=
  (List.range players).all fun j => i = j || m.total rows j + m.rest rows < m.total rows i

/-- Players who can still have the most points alone at the end, if they win all rounds that are left and the others get nothing. A player who is not in this list only watches. -/
def hopeful (players : Nat) (rows : List Row) : List Nat :=
  (List.range players).filter fun i => (List.range players).all fun j => i = j || m.total rows j < m.total rows i + m.rest rows

private theorem le_foldl_max (l : List Nat) (n : Nat) : n ≤ l.foldl max n ∧ ∀ x ∈ l, x ≤ l.foldl max n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    refine ⟨Nat.le_trans (Nat.le_max_left ..) (ih (max n a)).1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right ..) (ih (max n x)).1
    · exact (ih (max n a)).2 x hx

theorem points_le_top (place : Nat) : m.points place ≤ m.top := by
  unfold points top
  by_cases h : place < m.places.length
  · simpa [List.getD_eq_getElem?_getD,h] using (le_foldl_max m.places 0).2 _ (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem tally_append (k : Nat) (a b : List Row) (i : Nat) : m.tally k (a ++ b) i = m.tally k a i + m.tally (k + a.length) b i := by
  induction a generalizing k with
  | nil => simp [tally]
  | cons r a ih =>
    simp only [List.cons_append,tally,ih,List.length_cons]
    rw [show k + 1 + a.length = k + (a.length + 1) by omega]
    omega

theorem tally_le (k : Nat) (rows : List Row) (i : Nat) : m.tally k rows i ≤ m.most k rows.length := by
  induction rows generalizing k with
  | nil => simp [tally,most]
  | cons r rows ih =>
    have row : (r[i]?).elim 0 m.points ≤ m.top := by
      cases r[i]? with
      | none => exact Nat.zero_le _
      | some p => exact m.points_le_top p
    exact Nat.add_le_add (Nat.mul_le_mul_left _ row) (ih _)

theorem most_mono (k a b : Nat) (h : a ≤ b) : m.most k a ≤ m.most k b := by
  induction a generalizing k b with
  | zero => simp [most]
  | succ a ih =>
    obtain ⟨b,rfl⟩ : ∃ c, b = c + 1 := ⟨b-1,by omega⟩
    exact Nat.add_le_add_left (ih _ _ (by omega)) _

private theorem gain_le {rows more : List Row} (few : rows.length + more.length ≤ m.rounds) (i : Nat) :
    m.total (rows ++ more) i ≤ m.total rows i + m.rest rows := by
  simp only [total,rest,tally_append,Nat.zero_add]
  exact Nat.add_le_add_left (Nat.le_trans (m.tally_le ..) (m.most_mono _ _ _ (by omega))) _

private theorem keeps_points (rows more : List Row) (i : Nat) : m.total rows i ≤ m.total (rows ++ more) i := by
  simp only [total,tally_append]; omega

/-- A settled match stays settled: no list of further rounds lets another player catch up. -/
theorem settled_sound {players i j : Nat} {rows more : List Row} (h : m.settled players rows i = true) (hj : j < players) (other : i ≠ j)
    (few : rows.length + more.length ≤ m.rounds) : m.total (rows ++ more) j < m.total (rows ++ more) i := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at this
  exact Nat.lt_of_le_of_lt (m.gain_le few j) (Nat.lt_of_lt_of_le (this.resolve_left other) (m.keeps_points rows more i))

/-- A player without hope never leads alone, whatever happens in the rounds that are left. -/
theorem hopeless_sound {players i : Nat} {rows more : List Row} (hi : i < players) (h : i ∉ m.hopeful players rows)
    (few : rows.length + more.length ≤ m.rounds) : ∃ j < players, i ≠ j ∧ m.total (rows ++ more) i ≤ m.total (rows ++ more) j := by
  simp only [hopeful,List.mem_filter,List.mem_range,hi,true_and,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Classical.not_forall] at h
  obtain ⟨j,hj,no⟩ := h
  have ⟨other,behind⟩ := not_or.mp no
  exact ⟨j,hj,other,Nat.le_trans (m.gain_le few i) (Nat.le_trans (Nat.le_of_not_lt behind) (m.keeps_points rows more j))⟩

/-- The match is over after these rounds. -/
def over (players : Nat) (rows : List Row) : Bool :=
  m.rounds ≤ rows.length || m.goal.any fun n => (m.leader? players rows).any fun i => n ≤ m.total rows i

/-- Play a match. `round` gives the places of round `k`, counted from zero. It also receives the only leader before this round. -/
def play (players : Nat) (round : Nat → Option Nat → Row) : List Row :=
  (List.range m.rounds).foldl (init := []) fun rows k => if m.over players rows then rows else rows ++ [round k (m.leader? players rows)]

/-- What a designer asks about one match. -/
structure Story where
  /-- The winner. See `champion?`. -/
  winner : Option Nat
  rounds : Nat
  /-- The rounds after which nobody could catch the winner any more. It is the number of all rounds if the last one still mattered. -/
  settled : Nat
  /-- The place of the winner after half of the rounds, rounded down. Zero is the first place. -/
  half : Nat
  /-- Changes of the only leader. -/
  swaps : Nat
  /-- Players without a chance to win before the last round. -/
  idle : Nat
  deriving Repr, DecidableEq, Inhabited

def story (players : Nat) (rows : List Row) : Story :=
  let n := rows.length
  let winner := m.champion? players rows
  let before (k : Nat) := rows.take k
  let first := winner.bind fun i => (List.range (n+1)).find? fun k => m.settled players (before k) i
  let half := before (n/2)
  let heads := (List.range (n+1)).filterMap fun k => m.leader? players (before k)
  {winner,rounds := n,settled := first.getD n
   half := winner.elim 0 fun i => (List.range players).countP fun j => m.total half i < m.total half j
   swaps := (heads.zip (heads.drop 1)).countP fun (a,b) => a != b
   idle := players - (m.hopeful players (before (n-1))).length}

end PointMatch
end Gamelib
