import Gamelib.Logic.CheckRevision

namespace CheckRevisionTest
open Gamelib

def limit (bound : Nat) : Check Nat := ⟨"cue delay", (· ≤ bound)⟩
#guard (limit 120).newlyAccepted (limit 100) [120,100,101,121,120] == [120,101,120]
#guard (limit 100).newlyAccepted (limit 120) [120,100,101,121,120] == []
#guard (limit 120).newlyAccepted (limit 100) [] == []
#guard (limit 120).newlyAccepted (limit 100) [80] == []

example : ¬(limit 120).Refines (limit 100) := fun h => by
  have bad := h 101 (by decide)
  contradiction

example : (limit 80).Refines (limit 120) :=
  Check.Refines.trans (b := limit 100)
    (by simp [Check.Refines, limit]; omega)
    (by simp [Check.Refines, limit]; omega)

def mute : Check Bool := ⟨"mute", (!·)⟩
def either : Check Bool := ⟨"any", fun _ => true⟩
example : mute.Refines either := by
  rw [Check.refines_iff _ _ [true,false] (by intro d; cases d <;> decide)]
  decide

end CheckRevisionTest
