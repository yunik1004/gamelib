import Gamelib.AI.Belief
import Gamelib.Simulation.StrategyConvergence

/-! Run `lake env lean --run GamelibTest/StrategyBenchmark.lean` to time each check.
Use the same Lean toolchain and machine for comparisons. The regression tests
check the results. They do not apply a time limit. -/

namespace GamelibTest.StrategyBenchmark
open Gamelib

private def reports (n : Nat) : Bool :=
  let team : Belief Nat := ⟨List.range n⟩
  let ally : Belief Nat := ⟨team.worlds.reverse⟩
  let move (x : Nat) := [x,x+1]
  let next := (team.share ally).predict move
  next.worlds == List.range (n+1)

private def openings (limit : Nat) : Bool :=
  let crowd : Population := ⟨10^10,by decide⟩
  let settle : MetaDynamics Nat := ⟨fun _ _ => .certain 0⟩
  crowd.auditSettlement settle [0,1,2,3] 1 limit == .cutoff &&
  crowd.auditSettlement settle [0,1,2,3] 0 limit == .failed [(0,0),(1,0),(2,0),(3,crowd.size)]

#guard reports 256
#guard openings 256

private def timeCheck (label : String) (check : Nat → Bool) (n : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  unless check n do throw (IO.userError s!"Failed {label}")
  let stop ← IO.monoMsNow
  IO.println s!"{label} ({n}) {stop-start} ms"

def run : IO Unit := do
  timeCheck "Reports" reports 10000
  timeCheck "Reports" reports 100000
  timeCheck "Opening limit" openings 1000

end GamelibTest.StrategyBenchmark

def main : IO Unit := GamelibTest.StrategyBenchmark.run
