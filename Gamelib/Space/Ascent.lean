/-! Bound the height of a player who jumps, climbs with stamina and rides the wind. -/

namespace Gamelib

/-- Heights in whole units. No ground lies above `ground`, and no wind lifts a player above `wind`. Between
two contacts with the ground a player climbs at most `climb` and jumps at most `hop`. -/
structure Ascent where
  ground : Int
  wind : Int
  climb : Nat
  hop : Nat

namespace Ascent

/-- The height of a player with the rest of the climb and of the jump. -/
structure State where
  z : Int
  climb : Nat
  hop : Nat

variable (a : Ascent)

/-- Every way to change the height. A step can last any time. -/
inductive Motion : State → Prop where
  | stand {z : Int} : z ≤ a.ground → Motion ⟨z,a.climb,a.hop⟩
  | up {s : State} {climb hop : Nat} : Motion s → climb ≤ s.climb → hop ≤ s.hop →
      Motion ⟨s.z+climb+hop,s.climb-climb,s.hop-hop⟩
  | down {s : State} {z : Int} : Motion s → z ≤ s.z → Motion {s with z}
  | lift {s : State} {z : Int} : Motion s → z ≤ a.wind → Motion {s with z}

/-- Nobody rises above this height. -/
def ceiling : Int := max a.ground a.wind + a.climb + a.hop

theorem below_ceiling {s : State} (h : a.Motion s) : s.z ≤ a.ceiling := by
  have : s.z + s.climb + s.hop ≤ a.ceiling ∧ s.climb ≤ a.climb ∧ s.hop ≤ a.hop := by
    unfold ceiling
    induction h with
    | stand h => simp only; omega
    | up _ _ _ ih => simp only at *; omega
    | down _ _ ih => simp only at *; omega
    | lift _ _ ih => simp only at *; omega
  omega

end Ascent
end Gamelib
