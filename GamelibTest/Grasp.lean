import Gamelib.Interaction.Grasp

/-! Test fingers and buttons for actions at the same time. -/

namespace Gamelib.GraspTest
open Gamelib

inductive Act where | steer | gas | slide | item | look deriving Repr, BEq
def pad : Grasp Act := {name := "pad", keys := [⟨.steer,"left stick","left thumb"⟩,⟨.gas,"A","right thumb"⟩,⟨.slide,"RB","right index"⟩,⟨.item,"X","right thumb"⟩,⟨.look,"RB","right middle"⟩]}

#guard (pad.clashes [.steer,.gas,.slide]).isEmpty
-- One thumb cannot hold the gas and press another button.
#guard pad.clashes [.steer,.gas,.item] == [(.gas,.item)]
-- One button cannot do two things in one moment.
#guard pad.clashes [.slide,.look] == [(.slide,.look)]
#guard pad.issues [[.steer,.gas],[.gas,.slide,.item]] == [([.gas,.slide,.item],[(.gas,.item)])]
-- The same action twice in a moment is no clash, and an action without a key needs no finger.
#guard (pad.clashes [.gas,.gas]).isEmpty && (({pad with keys := pad.keys.drop 2} : Grasp Act).clashes [.steer,.gas,.item]).isEmpty
#guard ({pad with keys := pad.keys.drop 2} : Grasp Act).missing [.steer,.slide] == [.steer]
#guard pad.fingers.length == 4 && (pad.clashes []).isEmpty

example (h : pad.clashes [.gas,.slide] = []) : "A" ≠ "RB" ∧ "right thumb" ≠ "right index" :=
  pad.clashes_nil (b := .slide) h (by simp) (x := ⟨.gas,"A","right thumb"⟩) (y := ⟨.slide,"RB","right index"⟩) rfl rfl rfl

end Gamelib.GraspTest
