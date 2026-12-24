import Gamelib.Logic.Unlock

open Gamelib

private def permit : Unlock Nat := ⟨[1], 2⟩
private def gate : Unlock Nat := ⟨[1,2,1], 3⟩
private def other : Unlock Nat := ⟨[7], 3⟩
private def free : Unlock Nat := ⟨[], 4⟩
private def rules := [gate, other, permit, free]
private def check (seed : List Nat) (steps : List (Unlock Nat)) :=
  Unlock.replay rules seed steps

#guard (check [1,1] []).toOption == some [1,1]
#guard (check [] [free]).toOption == some [4]
#guard (check [1] [permit,gate]).toOption == some [1,2,3]
#guard (check [7] [other]).toOption == some [7,3]
#guard ((Unlock.plan? rules [1] 3).bind fun plan => (check [1] plan).toOption) == some [1,2,3]
#guard (check [1] [gate,permit]).toOption.isNone

#guard Unlock.chain [0,1,2,3] == [⟨[0],1⟩,⟨[1],2⟩,⟨[2],3⟩]
#guard Unlock.chain [5] == []
#guard Unlock.chain ([] : List Nat) == []
#guard Unlock.closure (Unlock.chain [0,1,2,3]) [0] == [0,1,2,3]
#guard Unlock.closure (Unlock.chain [0,1,2,3]) [2] == [2,3]
#guard Unlock.closure (Unlock.chain [0,1,2,3]) [] == []
-- A repeated fact makes a later stage open the first one again.
#guard Unlock.chain [1,2,1] == [⟨[1],2⟩,⟨[2],1⟩]

private def issue (seed : List Nat) (steps : List (Unlock Nat)) :=
  match check seed steps with
  | .ok _ => none
  | .error e => some e

#guard issue [] [gate] == some (.missing 0 3 [1,2,1])
#guard issue [1] [free,gate,permit] == some (.missing 1 3 [2])
#guard issue [1] [permit,other] == some (.missing 1 3 [7])
#guard issue [1] [permit,gate,permit] == some (.repeated 2 2)
#guard issue [2] [permit] == some (.repeated 0 2)
#guard issue [1] [permit,⟨[],3⟩] == some (.unauthorized 1 3)
#guard issue [1,2] [⟨[1,1,2],3⟩] == some (.unauthorized 0 3)
#guard issue [1,2] [⟨[1,2],3⟩] == some (.unauthorized 0 3)
#guard issue [3] [⟨[],3⟩] == some (.unauthorized 0 3)

example {seed result : List Nat} {steps : List (Unlock Nat)}
    (ok : Unlock.replay rules seed steps = .ok result) :
    result = seed ++ steps.map Unlock.grants ∧
    (∀ step ∈ steps, step ∈ rules) ∧ ∀ fact ∈ result, Unlock.Obtainable rules seed fact :=
  Unlock.replay_spec rules ok

private def byIndex (indices : List Nat) := Unlock.replayIndices rules [1] indices

private def indexIssue (indices : List Nat) :=
  match byIndex indices with
  | .ok _ => none
  | .error e => some e

#guard (byIndex []).toOption == some [1]
#guard (byIndex [2,0,3]).toOption == some [1,2,3,4]
#guard indexIssue [4,2,0] == some (.unknownIndex 0 4)
#guard indexIssue [2,10^20,0] == some (.unknownIndex 1 (10^20))
#guard indexIssue [2,0,4] == some (.unknownIndex 2 4)
#guard indexIssue [0,4] == some (.missing 0 3 [2])
#guard indexIssue [2,2,4] == some (.repeated 1 2)

example (indices result : List Nat) (ok : byIndex indices = .ok result) :
    ∀ f ∈ result, Unlock.Obtainable rules [1] f := by
  obtain ⟨_, _, checked⟩ := Unlock.replayIndices_spec rules ok
  exact (Unlock.replay_spec rules checked).2.2

private def trial (id : Nat) := id == 1 || id == 4
private def allItems (_ : Nat) := true
private def saved := [3,1,3,2]

#guard Unlock.availability saved trial 1 == .usable
#guard Unlock.availability saved trial 2 == .deferred
#guard Unlock.availability saved trial 4 == .locked
#guard Unlock.availability saved trial 5 == .excluded
#guard Unlock.newlyUsable saved trial allItems == [3,2]
#guard Unlock.newlyUsable saved trial trial == []
#guard Unlock.newlyUsable [] trial allItems == []
#guard Unlock.newlyUsable saved allItems trial == []
#guard Unlock.newlyUsable saved trial (· == 2) == [2]
#guard ((check [1] [permit,gate]).toOption.map
  (fun earned => Unlock.newlyUsable earned trial allItems)) == some [2,3]
