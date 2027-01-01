import Gamelib.Verification.Balance.Claim

/-! Claims about many matches that end early. If no match gives more points than the claim allows, the answer must be the one of the complete run. -/

namespace GamelibTest.BalanceClaim
open Gamelib Gamelib.Lab

/-- A coin that wins `percent` of 100 matches, with a draw in one of ten. -/
def coin (percent seed k : Nat) : Nat := let d := Dice.ofSeed (seed*100000+k); let (draw,d) := d.roll 10; if draw = 0 then 1 else if (d.roll 100).1 < percent then 2 else 0
def claim (percent n least most seed : Nat) : Claim := {n,play := coin percent seed,holds := fun p => least*2*n ≤ 100*p && 100*p ≤ most*2*n,most := 2}

/-- Limits with one end and with two ends, below, near and above the result, and blocks of different length. -/
def cases : List Claim := [10,50,90].flatMap fun percent => [(0,50),(50,100),(40,60),(0,100),(70,60)].flatMap fun (least,most) => [0,1,7,64].map fun n => claim percent n least most (percent+n)
#guard cases.length = 60 && (cases.any (·.whole)) && (cases.any (!·.whole))
#guard [(1,1),(8,3),(16,8),(100,2),(0,0)].all fun (block,tasks) => verdicts cases block tasks == cases.map (·.whole)

/-! The points decide it, and the claim ends without the other matches. A match that never ends would stop this check. -/
partial def forever (k : Nat) : Nat := forever (k+1)
/-- The first 30 matches are won. So 60 of 100 points are sure, and no other match counts. -/
def early : Claim := {n := 50,play := fun k => if k < 30 then 2 else forever k,holds := (60 ≤ ·),most := 2}
#guard early.verdict 10 2
/-- Lost matches settle a claim too, and so does a limit that no result can miss or reach. -/
def lost : Claim := {n := 50,play := fun k => if k < 30 then 0 else forever k,holds := (60 ≤ ·),most := 2}
#guard !lost.verdict 10 2 && {lost with holds := fun _ => true,play := forever}.verdict && !{lost with holds := (100 < ·),play := forever}.verdict

/-- One more match can still change the answer, so the claim plays it. -/
def close (last : Nat) : Claim := {n := 10,play := fun k => if k = 9 then last else 1,holds := (10 ≤ ·)}
#guard (close 1).verdict && !(close 0).verdict

/-- Points above `most` break the promise of a claim. The run finds them in each block that it plays, and then there is no answer, also if the claim should be false. -/
def wrong : Claim := {n := 10,play := fun k => if k = 2 then 100 else 0,holds := (5 ≤ ·)}
#guard wrong.whole && wrong.answer 1 == none && !wrong.verdict 1 && {wrong with holds := (· < 5)}.answer 1 == none && !{wrong with holds := (· < 5)}.verdict 1
#guard (wrong.issue? "points" 1).any (·.endsWith "so the claim has no answer. Correct `most`.") && {wrong with most := 100}.verdict && ({wrong with most := 100}.issue? "points").isNone
/-- A broken promise after the last block stays unseen, because the claim does not play this match. The answer differs from the one of the complete run then. -/
def late : Claim := {wrong with play := fun k => if k = 9 then 100 else 0}
#guard late.whole && late.answer 1 == some false && late.issue? "points" 1 == some "points: the claim does not hold."

/-- Two samples play in turn. The first one wins all of its matches and the second one a half, so the mean is 75 percent. -/
def mean_ (low high : Rat) (n : Nat := 20) : Claim := .about [fun _ => 2,fun k => 2*(k%2)] n fun x => low ≤ x && x ≤ high
#guard (mean_ 75 75).verdict && !(mean_ 76 100).verdict && !(mean_ 0 74).verdict && (mean_ 75 75).n = 40 && (List.range 4).map (mean_ 0 0).play == [2,0,2,2]
#guard (mean_ 0 0 0).verdict && (Claim.about [] 20 (· = 0)).verdict

example (n : Nat) (holds : Nat → Bool) (block tasks : Nat) (win : Nat → Bool) :
    let c : Claim := {n,play := fun k => if win k then 1 else 0,holds}
    c.verdict block tasks = c.whole := by
  intro c
  apply Claim.verdict_eq
  intro k _
  simp only [c]
  split <;> omega
end GamelibTest.BalanceClaim
