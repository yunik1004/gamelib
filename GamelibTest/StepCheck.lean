import Gamelib.Simulation.StepCheck

/-! Keep the game state after an expected rejection. Check the next signal list. -/

namespace GamelibTest.StepCheck
open Gamelib

private def pay : Gamelib.System Nat Nat Nat where
  initial := 5
  step coins n := if n ≤ coins then some ⟨coins-n,[n,coins-n]⟩ else none

private def rows : List (Gamelib.StepCheck String Nat (List Nat)) :=
  [⟨"debit",3,some [3,2]⟩,⟨"debit",3,none⟩,⟨"debit",2,some [2,0]⟩]

private def check := pay.checkSteps Change.signals (K := String)
#guard check rows matches .ok 0
#guard check [] matches .ok 5
#guard Gamelib.StepCheck.accepted rows == [3,2]
#guard check (rows ++ [⟨"debit",1,some [1]⟩]) matches .error ⟨3,_,none⟩
#guard check [⟨"a",2,none⟩] matches .error ⟨0,_,some [2,3]⟩
#guard check [⟨"a",2,some [2,3]⟩,⟨"a",1,some [2,1]⟩,⟨"a",5,some []⟩] matches
  .error ⟨1,⟨"a",1,some [2,1]⟩,some [1,2]⟩
#guard check (List.replicate 100000 ⟨"no credit",6,none⟩ ++ rows) matches .ok 0

private def resume := pay.checkStepsFrom Change.signals (K := String)

-- Each split keeps the checkpoint balance, even after a rejected debit.
#guard (List.range (rows.length+1)).all fun i =>
  let split := (check (rows.take i)).bind fun s => resume s (rows.drop i)
  split.toOption == (check rows).toOption
#guard resume 2 [] matches .ok 2
#guard resume 2 [⟨"debit",3,none⟩] matches .ok 2
#guard resume 2 (rows.drop 1) matches .ok 0
#guard resume 2 rows matches .error ⟨0,_,none⟩
-- The mismatch is row 1 in the resumed segment and row 2 in the full trace.
private def wrong := [rows[1],⟨"debit",2,some [2,1]⟩]
#guard resume 2 wrong matches .error ⟨1,⟨"debit",2,some [2,1]⟩,some [2,0]⟩
#guard check (rows[0] :: wrong) matches .error ⟨2,_,some [2,0]⟩

-- A failed replay can stop before the action under test.
#guard pay.rejectsAt [3,3,2] 1
#guard !(pay.rejectsAt [3,3,2] 2)
#guard !(pay.rejectsLast [6,3])
#guard pay.rejectsLast [3,3]
#guard pay.rejectsLast [6]
#guard !(pay.rejectsLast [])
#guard !(pay.rejectsAt [1] 1)
#guard !(pay.rejectsAt [6] 100)
#guard !(pay.rejectsLast [3,2])
#guard pay.rejectsAtFrom 2 [3] 0
#guard !(pay.rejectsAtFrom 3 [3] 0)
#guard pay.rejectsLast (List.replicate 100000 0 ++ [6])

def debit (cash price : Nat) : Option Nat :=
  if price ≤ cash then some (cash - price) else none

def ledger := Gamelib.System.ofPartial 5 debit
#guard ledger.rejectsLast [3,3]
#guard !ledger.rejectsLast [6,3]
#guard ledger.rejectsAtFrom 0 [1,0] 0
#guard (ledger.replay [3,2]).any (fun c => c.state == 0 && c.signals.isEmpty)
#guard ledger.endpoint 3 [] == some 3
#guard ledger.endpoint 3 [2,2] == none
example (s : Nat) (ns : List Nat) : ledger.endpoint s ns = ns.foldlM debit s :=
  Gamelib.System.endpoint_ofPartial 5 debit s ns

private def medals := Gamelib.System.recordOnce Nat [7,3]
#guard (Gamelib.System.recordOnce Nat).endpoint [] [] == some []
#guard (medals.replay [4,9]).any (fun c => c.state == [9,4,7,3] && c.signals.isEmpty)
#guard medals.rejectsLast [3]
#guard medals.rejectsLast [4,9,4]
#guard medals.rejectsAt [4,7,4] 1
#guard !medals.rejectsLast [4,7,4]
-- A saved history replaces the initial list. Duplicate old entries stay in place.
#guard medals.endpoint [4,4] [7,3] == some [3,7,4,4]
#guard medals.rejectsAtFrom [4,4] [7,4] 1
#guard medals.checkSteps Change.state
  [⟨1,7,none⟩,⟨2,4,some [4,7,3]⟩,⟨3,4,none⟩] matches .ok [4,7,3]
example (seen inputs : List Nat) (ok : inputs.Nodup) (fresh : ∀ k ∈ inputs, k ∉ seen) :
    medals.endpoint seen inputs = some (inputs.reverse ++ seen) :=
  (Gamelib.System.endpoint_recordOnce_iff [7,3] seen inputs _).mpr ⟨ok, fresh, rfl⟩

end GamelibTest.StepCheck
