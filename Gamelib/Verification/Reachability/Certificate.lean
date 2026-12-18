import Gamelib.Verification.Reachability.Exclusion

/-! Validate a proposed route result against a distance table without running a search. -/

namespace Gamelib.System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E) [DecidableEq A]

/-- Replay a candidate with the original system and check exclusions with the supplied lookup. -/
def Internal.checkRouteWith (prepare : S → List A × (A → Option (Change S E)))
    (actions : S → List A) (limit : Nat) (goal : S → Bool)
    (depth : Std.HashMap S Nat) : RouteResult A → Bool
  | .found path =>
    path.length ≤ limit && (m.endpointBy actions m.initial path).any goal &&
      Internal.excludesWith m prepare goal (some path.length) depth
  | .unreachable => Internal.excludesWith m prepare goal none depth
  | .cutoff => Internal.excludesWith m prepare goal (some (limit+1)) depth
  | .invalidCertificate => false

/-- A found path needs a replay and an exclusion of shorter paths. A cutoff
excludes goals through the limit. Unreachability needs an unbounded exclusion.
An invalid certificate never passes. -/
def checkRouteBy (actions : S → List A) (limit : Nat) (goal : S → Bool)
    (depth : Std.HashMap S Nat) : RouteResult A → Bool :=
  Internal.checkRouteWith m (fun s => (actions s,m.step s)) actions limit goal depth

theorem checkRouteBy_sound [LawfulBEq S] {actions : S → List A} {limit : Nat}
    {goal : S → Bool} {depth : Std.HashMap S Nat} {result : RouteResult A}
    (checked : m.checkRouteBy actions limit goal depth result) :
    RouteResult.Spec (m.ReachesBy actions goal) limit result := by
  cases result with
  | found path =>
    simp only [checkRouteBy,Internal.checkRouteWith,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨(m.reachesBy_iff_endpointBy actions goal path).mpr checked.1.2,
      checked.1.1,fun _ reaches => by simpa using m.excludesBy_sound checked.2 reaches⟩
  | unreachable =>
    simp only [checkRouteBy,Internal.checkRouteWith] at checked
    intro path reaches
    simpa using m.excludesBy_sound checked reaches
  | cutoff =>
    simp only [checkRouteBy,Internal.checkRouteWith] at checked
    intro path reaches
    simpa [Nat.succ_le_iff] using m.excludesBy_sound checked reaches
  | invalidCertificate => contradiction

/-- Validate a route claim with the same choices at every state. -/
def checkRoute (actions : List A) (limit : Nat) (goal : S → Bool)
    (depth : Std.HashMap S Nat) (result : RouteResult A) : Bool :=
  m.checkRouteBy (fun _ => actions) limit goal depth result

theorem checkRoute_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {goal : S → Bool} {depth : Std.HashMap S Nat} {result : RouteResult A}
    (checked : m.checkRoute actions limit goal depth result) :
    m.RouteSpec actions limit goal result :=
  (m.checkRouteBy_sound (actions := fun _ => actions) (limit := limit) (goal := goal)
    (depth := depth) (result := result) checked).transfer (m.reachesBy_fixed actions goal)

end Gamelib.System
