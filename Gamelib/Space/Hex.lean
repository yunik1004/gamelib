import Gamelib.Space.Network

/-! Measure hexagonal grid distances and restrict movement to allowed cells. -/

namespace Gamelib

/-- Signed axial coordinates. The third cube coordinate is `-q - r`. -/
structure Hex where
  q : Int
  r : Int
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Hex

/-- Visit the six cells in cyclic order. Start at offset `(1,0)`, then `(1,-1)`. -/
def neighbors (p : Hex) : List Hex :=
  [⟨p.q+1,p.r⟩, ⟨p.q+1,p.r-1⟩, ⟨p.q,p.r-1⟩,
   ⟨p.q-1,p.r⟩, ⟨p.q-1,p.r+1⟩, ⟨p.q,p.r+1⟩]

/-- Count steps on the grid without obstacles or wraparound. -/
def distance (a b : Hex) : Nat :=
  let q := a.q - b.q
  let r := a.r - b.r
  max (max q.natAbs r.natAbs) (q+r).natAbs

theorem distance_comm (a b : Hex) : a.distance b = b.distance a := by
  simp only [distance]
  congr 1
  · congr 1 <;> omega
  · omega

@[simp] theorem distance_eq_zero_iff (a b : Hex) : a.distance b = 0 ↔ a = b := by
  cases a
  cases b
  simp only [distance, Hex.mk.injEq]
  omega

private theorem distance_le_iff (a b : Hex) (n : Nat) :
    a.distance b ≤ n ↔
      (a.q-b.q).natAbs ≤ n ∧ (a.r-b.r).natAbs ≤ n ∧
        (a.q-b.q + (a.r-b.r)).natAbs ≤ n := by
  simp [distance, Nat.max_le]

theorem distance_triangle (a b c : Hex) :
    a.distance c ≤ a.distance b + b.distance c := by
  have ab := (distance_le_iff a b _).mp (Nat.le_refl _)
  have bc := (distance_le_iff b c _).mp (Nat.le_refl _)
  rw [distance_le_iff]
  refine ⟨?_,?_,?_⟩ <;> omega

theorem mem_neighbors_iff (a b : Hex) : b ∈ a.neighbors ↔ a.distance b = 1 := by
  have one : a.distance b = 1 ↔ a.distance b ≤ 1 ∧ a.distance b ≠ 0 := by omega
  rw [one, distance_le_iff, Ne, distance_eq_zero_iff]
  cases a
  cases b
  simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false, Hex.mk.injEq]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h <;> omega
  · intro h
    omega

/-- Keep an edge only if both cells pass `allowed`. Blocked cells have no edges.
As in any `Network`, a zero-step walk can stay at its starting cell. -/
def network (allowed : Hex → Bool) : Network Hex :=
  ⟨fun a => if allowed a then a.neighbors.filter allowed else []⟩

theorem mem_network_iff (allowed : Hex → Bool) (a b : Hex) :
    b ∈ (network allowed).neighbors a ↔ allowed a ∧ allowed b ∧ a.distance b = 1 := by
  cases h : allowed a <;> simp [network, h, mem_neighbors_iff, and_comm]

/-- Obstacles can increase the number of steps required to reach the destination. -/
theorem distance_le_walk {allowed : Hex → Bool} {a b : Hex} {n : Nat}
    (path : (network allowed).Walk a b n) : a.distance b ≤ n := by
  induction path with
  | here => simp
  | snoc _ edge ih =>
    exact Nat.le_trans (distance_triangle _ _ _)
      (Nat.add_le_add ih (Nat.le_of_eq ((mem_network_iff ..).mp edge).2.2))

end Hex
end Gamelib
