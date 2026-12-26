import Gamelib

namespace GamelibTest.Progress
open Gamelib

private def chain : Gamelib.Progress Nat :=
  ⟨[0,1,2], fun n => [n,n-1], (· == 0), id⟩

example : chain.valid := chain.issues_iff.mp (by decide)

example : chain.SoftlockFree 2 :=
  chain.safe (chain.checked (by decide)) (by decide)

#guard ({chain with next := fun n => [n]} : Gamelib.Progress Nat).issues == [1,2]
#guard ({chain with states := [0,2]} : Gamelib.Progress Nat).issues == [2]
#guard (allocations (fun _ : Nat => [1,1,2]) [0,1]).length == 2
#guard (allocations (fun _ : Nat => [1,2]) [0,1,2]).isEmpty

private def generated := progressTo chain.states chain.next chain.goal
#guard generated.issues.isEmpty
#guard generated.states.map generated.rank == [0,1,2]
#guard (progressTo [0,1] (fun n => [n]) (· == 0)).issues == [1]
#guard (progressTo [0,1] (fun _ => [2]) (fun _ => true)).issues == [0,1]
#guard allocations (fun _ : Nat => [0,1]) [2,3] == [[(2,1),(3,0)],[(2,0),(3,1)]]
#guard (allocations (fun _ : Nat => ([] : List Nat)) [0]).isEmpty
#guard allocations (fun _ : Nat => ([] : List Nat)) [] == [[]]

end GamelibTest.Progress
