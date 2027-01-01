import Gamelib.Verification.VariantPlan.Basic

open Gamelib
namespace VariantPlanTest

-- A single game state may have several different sets of surviving variants.
def loopGame : System Unit Unit Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def chain : VariantPlan Unit Unit Unit Nat :=
  ⟨fun _ => [0,1,2],fun _ _ _ u v => v == u+1⟩
#guard chain.findConflict loopGame [()] 3 == .found [(),(),()]

-- Enumerate all directed relations on three variants and all four-state runs.
def compare (mask : Nat) :=
  let edge := fun u v => mask.testBit (3*u+v)
  let p : VariantPlan Unit Unit Unit Nat :=
    ⟨fun _ => [0,1,2],fun _ _ _ => edge⟩
  let vals := [0,1,2]
  let expected := vals.filter fun d => vals.any fun a => vals.any fun b =>
    vals.any fun c => edge a b && edge b c && edge c d
  p.survivors loopGame [(),(),()] == some expected
#guard (List.range 512).all compare

end VariantPlanTest
