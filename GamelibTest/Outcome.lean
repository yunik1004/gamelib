import Gamelib.Verification.Outcome
import Gamelib.Verification.Matching
import Gamelib.Verification.Reachability.Trace
import Gamelib.Verification.Reachability.Search

/-! Distinguish a missing witness from an exclusion, an error and a budget stop. -/

namespace GamelibTest.Outcome
open Gamelib Gamelib.Verification Gamelib.Motion

private def toggle : Gamelib.System Bool Unit Int :=
  ⟨false,fun s _ => some ⟨!s,[1]⟩⟩

#guard Outcome.route (toggle.findRoute [()] 0 id) == .cutoff
#guard Outcome.route (toggle.findRoute [()] 1 id) == .witness
#guard Outcome.route (toggle.findRoute [()] 0 (!·)) == .witness
#guard Outcome.route (toggle.findRoute [()] 1 (fun _ => false)) == .excluded
#guard Outcome.route (A := Unit) .invalidCertificate == .invalidCertificate
#guard Outcome.report (.found [()] true "conflict") == .witness
#guard Outcome.search (toggle.counterexample [()] 1 (fun _ => true)) == .cutoff
#guard Outcome.search (toggle.counterexample [()] 0 (fun _ => false)) == .witness
#guard Outcome.peak (toggle.peak [()] 0 Bool.toNat) == .cutoff
#guard Outcome.peak (toggle.peak [()] 1 Bool.toNat) == .witness
#guard Outcome.loop (toggle.findLoop (fun _ _ _ => true) [()] 2) == .witness
#guard Outcome.loop (toggle.findLoop (fun _ _ _ => false) [()] 3) == .excluded
#guard Outcome.branch (.shadowed [1]) == .excluded
#guard Outcome.branch (A := Nat) .unknownRow == .invalidInput

private def next (n : Bool) : Except Unit Bool := .ok (!n)
#guard Outcome.orbit (Orbit.scan next false 1) == .cutoff
#guard Outcome.orbit (Orbit.scan next false 2) == .witness

#guard Outcome.cash (toggle.auditCash [()] 0 0) == .budget
#guard Outcome.cash (toggle.auditCash [()] 0 2) == .witness
#guard Outcome.cash (toggle.auditCash [] 0 2) == .excluded
#guard Outcome.cash (toggle.auditCash [()] (-1) 2) == .invalidInput
#guard Outcome.production (Exchange.audit ([] : List (Exchange Unit)) (fun _ => 0) 0) == .budget
#guard Outcome.production (Exchange.audit ([] : List (Exchange Unit)) (fun _ => 0) 1) == .excluded

#guard Outcome.matching (Matching.mk [] []).solve == .witness
#guard Outcome.matching (Matching.mk [[]] []).solve == .excluded
#guard Outcome.matching (Matching.mk [[0]] []).solve == .invalidInput
#guard Outcome.matching .invalidCertificate == .invalidCertificate

private def waiting : Model Bool := ⟨[false,true],fun b => if b then [] else [false,true]⟩
private def eventual : LTL Bool := .eventually (.atom id)
#guard Outcome.temporal (waiting.countertrace false eventual 9) == .budget
#guard Outcome.temporal (waiting.countertrace false eventual 10) == .witness
#guard Outcome.temporal (waiting.countertrace true eventual 10) == .excluded
#guard Outcome.temporal ({waiting with states := [true]}.countertrace false eventual) == .invalidInput
#guard Outcome.temporal (S := Bool) (.error .invalidWitness) == .invalidCertificate

private def swing : RigidSweep := ⟨{},{rotation := {q := ⟨0,0,0,1⟩}}⟩
private def point (x y : Rat) : Sphere Unit := {id := (),center := ⟨x,y,0⟩,radius := 0}
private def check (b : Sphere Unit) (budget : Nat) :=
  Outcome.contact (RotationSearch.search swing ⟨{},{}⟩ (point 2 0) b budget)

#guard check (point (8/5) (6/5)) 0 == .unresolved
#guard check (point (8/5) (6/5)) 1 == .witness
#guard check (point 0 3) 4 == .excluded
#guard [Outcome.cutoff,.budget,.unresolved,.invalidInput,.invalidCertificate].all (!·.conclusive)

#guard Outcome.collision (.found [1] [2]) == .witness
#guard Outcome.collision (A := Nat) .cutoff == .cutoff
#guard Outcome.nesting (.throughLimit 1 [0]) == .cutoff
#guard Outcome.nesting (.bounded 1 [0]) == .excluded
#guard Outcome.unboundedRun (.longest [] [1]) == .excluded
#guard Outcome.unboundedRun (.unbounded [] [1]) == .witness
#guard Outcome.repair (A := Nat) (.invalidRow "unknown") == .invalidInput
#guard Outcome.repair (.assigned [1] ["unmet"] 1) == .witness
#guard Outcome.trap (S := Bool) (.trapped [1]) == .witness
#guard Outcome.trap (S := Bool) (A := Nat) .invalidCertificate == .invalidCertificate
#guard Outcome.triggeredTrap (S := Bool) (A := Nat) .inactive == .excluded
#guard Outcome.triggeredTrap (S := Bool) (A := Nat) .cutoff == .cutoff

#guard Outcome.unsettled (.failed [(0,3)]) == .witness
#guard Outcome.unsettled (A := Nat) .cutoff == .cutoff
#guard Outcome.unsettled (A := Nat) .invalidRoster == .invalidInput
#guard Outcome.unsettled (A := Nat) .passed == .excluded

end GamelibTest.Outcome
