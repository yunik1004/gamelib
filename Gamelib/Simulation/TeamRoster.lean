import Gamelib.Core.Grouping.Distinct

/-! Check party sizes and team assignments against the expected seats and participants.
Keep the order of teams and players for display and scoring. -/

namespace Gamelib

/-- A proposed assignment. Supply the expected players and team sizes separately. -/
structure TeamRoster (Team Player : Type) where
  teams : List (Team × List Player)
  deriving DecidableEq, Repr, Inhabited

namespace TeamRoster
variable {T P S : Type} (r : TeamRoster T P)

/-- Players in team order, then seat order. -/
def players := r.teams.flatMap Prod.snd

/-- Check one party before assigning teams. Both limits are inclusive.
Reject a zero minimum, an empty party and repeated player IDs.
Supply a lawful equality and a compatible hash for IDs. -/
def partyFits [BEq P] [Hashable P] (minimum maximum : Nat) (ids : List P) : Bool :=
  0 < minimum && minimum ≤ ids.length && ids.length ≤ maximum && nodupIndexed ids

theorem partyFits_iff [BEq P] [Hashable P] [LawfulBEq P] (minimum maximum : Nat) (ids : List P) :
    partyFits minimum maximum ids ↔
      0 < minimum ∧ minimum ≤ ids.length ∧ ids.length ≤ maximum ∧ ids.Nodup := by
  simp [partyFits,nodupIndexed_iff,and_assoc]

/-- Replace one player in a party. Keep the order of the other seats.
Reject duplicate IDs, an absent outgoing ID or an incoming ID already in the party.
This also rejects a swap with the same ID. Check size and timing rules separately. -/
def substitute? [BEq P] [Hashable P] (ids : List P) (outgoing incoming : P) :
    Option (List P) :=
  if ids.contains outgoing && !ids.contains incoming && nodupIndexed ids then
    some (ids.map fun p => if p == outgoing then incoming else p)
  else none

theorem substitute?_eq_some [BEq P] [Hashable P] [LawfulBEq P]
    {ids result : List P} {outgoing incoming : P} :
    substitute? ids outgoing incoming = some result ↔
      outgoing ∈ ids ∧ incoming ∉ ids ∧ ids.Nodup ∧
        result = ids.map (fun p => if p == outgoing then incoming else p) := by
  unfold substitute?
  split <;> simp_all [nodupIndexed_iff,and_assoc] <;> grind

/-- A successful substitution preserves the party size and distinct IDs.
It preserves both acceptance and rejection for every pair of size limits. -/
theorem partyFits_substitute [BEq P] [Hashable P] [LawfulBEq P]
    {ids result : List P} {outgoing incoming : P}
    (h : substitute? ids outgoing incoming = some result) (minimum maximum : Nat) :
    partyFits minimum maximum result ↔ partyFits minimum maximum ids := by
  obtain ⟨_,fresh,nd,rfl⟩ := substitute?_eq_some.mp h
  have kept : (ids.map (fun p => if p == outgoing then incoming else p)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne
    dsimp
    split <;> split <;> grind
  simp [partyFits_iff,kept,nd]

/-- Check exact team sizes and player identities in any order. Require at least
one team, positive sizes, distinct team IDs and distinct player IDs.
List only active participants. Omit spectators and substitutes. -/
def fits [DecidableEq T] [DecidableEq P] (sizes : List (T × Nat)) (expected : List P) : Bool :=
  !sizes.isEmpty && sizes.all (fun row => row.2 > 0) &&
  decide (sizes.map Prod.fst).Nodup && decide expected.Nodup &&
  decide ((r.teams.map fun (t,ps) => (t,ps.length)).Perm sizes) &&
  decide (r.players.Perm expected)

theorem fits_iff [DecidableEq T] [DecidableEq P] (sizes : List (T × Nat)) (expected : List P) :
    r.fits sizes expected ↔ sizes ≠ [] ∧ (∀ row ∈ sizes, 0 < row.2) ∧
      (sizes.map Prod.fst).Nodup ∧ expected.Nodup ∧
      (r.teams.map fun (t,ps) => (t,ps.length)).Perm sizes ∧ r.players.Perm expected := by
  simp [fits,and_assoc]

/-- A player cannot occupy two seats in a valid assignment. -/
theorem players_nodup [DecidableEq T] [DecidableEq P] {sizes : List (T × Nat)} {expected : List P}
    (h : r.fits sizes expected) : r.players.Nodup := by
  obtain ⟨_,_,_,nd,_,perm⟩ := (r.fits_iff _ _).mp h
  exact perm.nodup_iff.mpr nd

/-- Sum the score of each seat in team order. Check `fits` or `fitsWithin` before using the result.
This function counts repeated seats in an unchecked assignment. -/
def totals [Add S] [Zero S] (score : P → S) : List (T × S) :=
  r.teams.map fun (t,ps) => (t,(ps.map score).sum)

/-- Check a complete assignment against inclusive team limits. Supply at least one
team. Each team and player ID must occur exactly once in each corresponding list.
Limits and costs must be positive. A team can have unused seats or no players. -/
def fitsWithin [DecidableEq T] [DecidableEq P] (limits : List (T × Nat)) (expected : List P)
    (cost : P → Nat := fun _ => 1) : Bool :=
  !limits.isEmpty && limits.all (fun row => row.2 > 0) &&
  decide (limits.map Prod.fst).Nodup && decide expected.Nodup &&
  decide ((r.teams.map Prod.fst).Perm (limits.map Prod.fst)) &&
  decide (r.players.Perm expected) && expected.all (fun p => cost p > 0) &&
  (r.totals cost).all fun used =>
    limits.any fun cap => decide (used.1 = cap.1 ∧ used.2 ≤ cap.2)

theorem fitsWithin_iff [DecidableEq T] [DecidableEq P] (limits : List (T × Nat))
    (expected : List P) (cost : P → Nat) :
    r.fitsWithin limits expected cost ↔ limits ≠ [] ∧ (∀ row ∈ limits, 0 < row.2) ∧
      (limits.map Prod.fst).Nodup ∧ expected.Nodup ∧
      (r.teams.map Prod.fst).Perm (limits.map Prod.fst) ∧ r.players.Perm expected ∧
      (∀ p ∈ expected, 0 < cost p) ∧
      ∀ used ∈ r.totals cost, ∃ cap ∈ limits, used.1 = cap.1 ∧ used.2 ≤ cap.2 := by
  simp [fitsWithin,and_assoc]

/-- A positive lower bound and a one-team limit are equivalent to a party check.
Each player uses one seat. -/
theorem partyFits_iff_fitsWithin [DecidableEq P] [Hashable P] (minimum maximum : Nat)
    (ids : List P) :
    partyFits minimum maximum ids ↔ 0 < minimum ∧ minimum ≤ ids.length ∧
      (TeamRoster.mk [((),ids)]).fitsWithin [((),maximum)] ids := by
  have seats : (ids.map fun _ => 1).sum = ids.length := by
    induction ids <;> simp_all [Nat.add_comm]
  simp [partyFits_iff,fitsWithin_iff,players,totals,seats]
  grind

/-- Grouping the scores of a valid roster preserves their sum. -/
private theorem sum_totals_of_perm [Add S] [Zero S]
    [Std.LawfulLeftIdentity (α := S) (· + ·) 0] [Std.Associative (α := S) (· + ·)]
    [Std.Commutative (α := S) (· + ·)] {expected : List P}
    (h : r.players.Perm expected) (score : P → S) :
    ((r.totals score).map Prod.snd).sum = (expected.map score).sum := by
  calc
    _ = (r.players.map score).sum := by
      clear h
      cases r with
      | mk teams =>
        induction teams with
        | nil => rfl
        | cons team rest ih =>
          simp only [totals,players,List.map_cons,List.sum_cons,List.flatMap_cons,
            List.map_append,List.sum_append] at *
          rw [ih]
    _ = _ := by
      rw [List.sum_eq_foldr,List.sum_eq_foldr]
      apply (h.map score).foldr_eq'
      intro x _ y _ z
      exact (Std.Associative.assoc y x z).symm.trans
        ((congrArg (· + z) (Std.Commutative.comm y x)).trans (Std.Associative.assoc x y z))

/-- An exact assignment preserves the total score. -/
theorem sum_totals [DecidableEq T] [DecidableEq P] [Add S] [Zero S]
    [Std.LawfulLeftIdentity (α := S) (· + ·) 0] [Std.Associative (α := S) (· + ·)]
    [Std.Commutative (α := S) (· + ·)] {sizes : List (T × Nat)} {expected : List P}
    (h : r.fits sizes expected) (score : P → S) :
    ((r.totals score).map Prod.snd).sum = (expected.map score).sum :=
  r.sum_totals_of_perm ((r.fits_iff _ _).mp h).2.2.2.2.2 score

/-- Spare seats do not change the total score. The score can differ from the seat cost. -/
theorem sum_totals_of_fitsWithin [DecidableEq T] [DecidableEq P] [Add S] [Zero S]
    [Std.LawfulLeftIdentity (α := S) (· + ·) 0] [Std.Associative (α := S) (· + ·)]
    [Std.Commutative (α := S) (· + ·)] {limits : List (T × Nat)} {expected : List P}
    {cost : P → Nat} (h : r.fitsWithin limits expected cost) (score : P → S) :
    ((r.totals score).map Prod.snd).sum = (expected.map score).sum :=
  r.sum_totals_of_perm ((r.fitsWithin_iff _ _ _).mp h).2.2.2.2.2.1 score

end TeamRoster
end Gamelib
