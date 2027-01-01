import Gamelib.Logic.Bands.Restrict
import Gamelib.Logic.Bands.Restrict.Basic
import Gamelib.Verification.Assignment.Choices
import Gamelib.Verification.AttemptPatch.Replay
import Gamelib.Verification.CueWindow.Timing
import Gamelib.Verification.Model.Predecessors
import Gamelib.Verification.Orbit
import Gamelib.Verification.Relocation.Diagnostics
import Gamelib.Verification.Assignment.Repair.Counts
import Gamelib.Verification.Model.Replay
import Gamelib.Verification.CostRoute.Tradeoffs.Spec

/-! Check range intersections, finite searches and replay limits. -/

namespace GamelibTest.VerificationBoundaries
open Gamelib

private def limits : List (Nat × Band Unit) :=
  [(1,⟨"minimum",2,none,()⟩),(1,⟨"maximum",0,some 4,()⟩)]
private def candidate : Band Nat := ⟨"prize",1,some 5,7⟩
private def edges (b : Band Nat) := (b.label,b.output,[1,2,3,4,5].map b.accepts)

#guard edges ((Band.restrictBy limits).run (1,candidate)).2 ==
  ("prize",7,[false,true,true,false,false])
#guard edges ((Band.Internal.restrictRanges [(1,⟨"",2,some 4,()⟩)]).run (2,candidate)).2 ==
  edges candidate
#guard !(List.range 6).any
  ((Band.restrictBy ((1,⟨"",4,none,()⟩) :: limits)).run (1,candidate)).2.accepts

private def different (x y : Nat × Nat) := x.2 != y.2
private def options (_ : Nat) := [0,1]
private def fits (p : Nat × Nat) : Bool := p.1 ≤ p.2
example : Assignment.checkChoices different options fits [0,1] [0,1] :=
  Assignment.solve_checkChoices different options fits (plan := [(0,0),(1,1)]) (by decide)
#guard !Assignment.checkChoices different options fits [0,1] [1,1]

private def exact (n : Nat) : Assignment.CountRule Bool := ⟨id,⟨n,n,by omega⟩⟩
private def repair req prefs accept := Assignment.repairCounts (fun _ _ => true) [[true,false]] exact (fun _ => 3) req prefs accept
#guard repair [0,1] [] (fun _ => true) == none
#guard repair [1] [0,0] (fun _ => true) == some ([true],[0,0],6)
#guard repair [1] [] (fun _ => false) == none

example (old new : AttemptPolicy Nat) (src : TicketSource Bool 2)
    (clean : old.firstChange new 0 1 0 = none) (extra : Nat) :
    new.resume src extra 0 1 (old.replay src 0 0 1 false 0) =
      old.replay src extra 0 1 false 0 := by
  simpa only [Nat.zero_add] using old.resume_of_no_change new 0 1 clean src 0 extra false

example (p : CueProgram Nat Nat Nat) (game : Gamelib.System Bool Nat Unit)
    (read : Bool → Nat → Change Bool Unit → List (CueTick Nat Nat Nat Nat))
    (closed : Bool → Bool) (path : List Nat)
    (bad : ReplayAudit.firstSignal.diagnose (p.watchBatches game read closed) path =
      some (.unfinished 0)) :
    ∃ prior t, prior <+: path ∧ p.failureTime game read closed prior = some (t,.unfinished 0) :=
  (p.diagnose_failureTime game read closed path (.unfinished 0)).mp bad

private def links (i : Nat) := if i ≤ 1 then [2,2] else [i]
#guard Model.backward links [0,1,2,3] [2] == [2,1,0]
#guard Model.backward links [] [2] == [2]
#guard Model.backward links [0,1,2,3] [] == []

private def step (n : Nat) : Except Unit Nat := .ok (n+1)
#guard ((Orbit.prepare step 0 0).totals (fun _ => -1)).firstShortage 0 == .cutoff
example (limit : Nat) (h : ((Orbit.prepare step 0 limit).totals (fun _ => -1)).firstShortage 0 = .cutoff) :
    ((Orbit.prepare step 0 limit).totals (fun _ => -1)).reserve.canFund? 0 = none := by
  rw [Orbit.canFund_eq_firstShortage,h]

private def slot : MountPath Nat Nat := ⟨1,[0]⟩
private def moves : List (Relocation Nat Nat) := [⟨slot,slot⟩]
example : Relocation.run [1] ([] : List (MountPath Nat Nat × Bool)) moves 0 =
    .error (.missing 0 slot) :=
  (Relocation.check_index_iff (roots := [1]) (items := []) (after := [])
    (moves := moves) (issue := .missing 0 slot) (by rfl)).mp rfl

private def loop : Lasso Bool := ⟨[false],true,[]⟩
example : (LTL.atom id).always.eventually.Holds loop.read 0 :=
  (loop.eventually_always_iff id 0).mpr rfl
example : ¬ (LTL.atom Bool.not).eventually.always.Holds loop.read 1 :=
  mt (loop.infinitely_often_iff Bool.not 1).mp (by decide)

example (game : Gamelib.System Nat Bool Unit) (cost spend : Nat → Bool → Change Nat Unit → Nat)
    (goal : Nat → Bool) (complete : game.FrontierSpec cost spend [] goal []) :
    ∀ path n, ¬game.Within cost spend 0 [] goal path n :=
  Gamelib.System.FrontierSpec.bestWithin game cost spend [] goal complete 0

end GamelibTest.VerificationBoundaries
