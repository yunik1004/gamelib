import Gamelib.Verification.Balance.Stored

/-! Clear verdicts about shares, means and their differences: lucky small samples that must fail, the share of wrong answers, the number of missing games, and stored trials that a change makes old. -/
namespace GamelibTest.BalanceStored
open Gamelib Lab

/-! One share. The same rate is luck in a small sample and clear in a large one. -/
#guard (Wins.mk 14 20).rate == 7/10 && !(Wins.mk 14 20).above (1/2) && (Wins.mk 1400 2000).above (1/2)
#guard !(Wins.mk 6 20).below (1/2) && (Wins.mk 600 2000).below (1/2) && !(Wins.mk 600 2000).above (1/2)
-- 115 of 240 games lie inside 42 to 62 of 100, but the sample does not show it.
#guard !(Wins.mk 115 240).between (42/100) (62/100) && (Wins.mk 2875 6000).between (42/100) (62/100)
-- A share on the limit is never clear, and neither is an empty sample. An end of zero or one is no limit.
#guard !(Wins.mk 5000 10000).above (1/2) && !(Wins.mk 5000 10000).below (1/2) && !(default : Wins).between 0 1 && (Wins.mk 0 100).between 0 (1/2)
#guard Wins.of ⟨#[true,false,true]⟩ == ⟨2,3⟩
example : (Wins.mk 1400 2000).below (1/2) = false := Wins.above_not_below (z := 5/2) (by decide +kernel)

/-! Lucky shares near zero and one, and lucky tiny samples. The old rule let all of these pass. -/
#guard !(Wins.mk 1 100).above (1/1000) && !(Wins.mk 99 100).below (999/1000) && (Wins.mk 1 1).above 0 && !(Wins.mk 0 100).above 0
#guard !(Wins.mk 4 4).above (1/2) && !(Wins.mk 0 4).below (1/2) && (Wins.mk 12 12).above (1/2) && (Wins.mk 5 100).above (1/1000) && (Wins.mk 0 1000).below (2/100)
-- More won games than games are no sample.
#guard !(Wins.mk 5 4).above (1/2) && !(Wins.mk 5 4).between 0 1 && !(Gap.apart ⟨50,40⟩ ⟨0,40⟩).above && !(Gap.paired 30 20 40).above (-1)
/-- The exact chance that `n` games with the true share `p` give a verdict that `clear` accepts. -/
def chance (n : Nat) (p : Rat) (clear : Wins → Bool) : Rat := Id.run do
  let mut part : Rat := (1-p)^n
  let mut sum : Rat := 0
  for k in List.range (n+1) do
    if clear ⟨k,n⟩ then sum := sum+part
    part := part*(n-k : Nat)/(k+1 : Nat)*p/(1-p)
  return sum
-- With the true share on the limit, a wrong clear answer has at most one of 160 cases, for each of these sizes and shares.
#guard [4,6,10,20,40,100,200].all fun n => [1,10,50,200,500,900,990,999].all fun (k : Nat) =>
  let p : Rat := k/1000; chance n p (·.above p) ≤ 1/160 && chance n p (·.below p) ≤ 1/160
-- The plain rule of `Band.judge` gives far more of them.
#guard 9/100 < chance 100 (1/1000) fun w => Band.judge ⟨0,1/1000⟩ w.won w.games (5/2) == .above

/-! The missing games. The number that `needs` gives is enough, and three games in 20 less are not. -/
def grown (w : Wins) (n : Nat) : Wins := ⟨(w.rate*n).floor.toNat+1,n⟩
#guard [Wins.mk 12 20,⟨23,40⟩,⟨115,240⟩,⟨22,40⟩].all fun w =>
  let b : Band := if w.games = 240 then ⟨42/100,62/100⟩ else ⟨1/2,1⟩
  match w.needs b with
  | some n => (grown w (n+n/50+2)).judge b == .inside && (grown w (n*17/20)).judge b == .unsure
  | none => false
#guard (Wins.mk 10 20).needs ⟨1/2,1⟩ == none && (default : Wins).needs ⟨0,1/2⟩ == none
#guard (Wins.mk 14 20).issue? "even" ⟨1/2,1⟩ ==
  some "even: 14 of 20 games are 70.0 of 100, and the target is 50.0 of 100 to 100.0 of 100. This can be luck. If the value stays the same, about 24 more games decide."
#guard (Wins.mk 1400 2000).issue? "even" ⟨1/2,1⟩ == none
#guard ((Wins.mk 1400 2000).issue? "even" ⟨0,1/2⟩).any (·.endsWith "The share is clearly above.") &&
  ((Wins.mk 10 20).issue? "even" ⟨1/2,1⟩).any (·.endsWith "Change the design or the claim.")

/-! Differences. -/
-- 53 against 44 of 100 in 240 games each is luck. The same shares in 6000 games are a clear lead, also above five points, but not above nine.
#guard !(Gap.apart ⟨127,240⟩ ⟨106,240⟩).above && (Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).above (5/100) && !(Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).above (9/100)
#guard (Gap.apart ⟨2640,6000⟩ ⟨3180,6000⟩).below && (Gap.apart ⟨2640,6000⟩ ⟨3180,6000⟩).above (-15/100) && (Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).between (5/100) (15/100)
-- Four gains of four, or four won against four lost games, are luck.
#guard !(Gap.paired 4 0 4).above && (Gap.paired 14 0 14).above && !(Gap.apart ⟨4,4⟩ ⟨0,4⟩).above && (Gap.apart ⟨15,15⟩ ⟨0,15⟩).above
#guard !(Gap.apart ⟨10,10⟩ ⟨0,0⟩).above && !(Gap.apart ⟨0,0⟩ ⟨0,0⟩).below 1
-- On the same seeds most luck cancels: 30 seeds of 1000 decide the difference, and two samples with other seeds do not.
#guard (Gap.paired 30 5 1000).above && !(Gap.apart ⟨530,1000⟩ ⟨505,1000⟩).above && (Gap.paired 30 5 1000).value == (Gap.apart ⟨530,1000⟩ ⟨505,1000⟩).value
-- Without a difference, a few seeds show nothing, and many show that the versions are nearly equal.
#guard !(Gap.paired 0 0 20).between (-5/100) (5/100) && (Gap.paired 0 0 1000).between (-5/100) (5/100) && !(Gap.paired 2 0 20).above && !(Gap.paired 0 0 0).above (-1)
#guard Gap.ofTrials ⟨#[true,true,false,true]⟩ ⟨#[true,false,true,false]⟩ == Gap.paired 2 1 4 && !(Gap.ofTrials ⟨#[true]⟩ ⟨#[]⟩).above (-1)
example : (Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).below 0 = false := Gap.above_not_below (z := 5/2) (by decide +kernel)
#guard (Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).issue? "lead" (5/100) == none
#guard ((Gap.apart ⟨127,240⟩ ⟨106,240⟩).issue? "lead").any (·.endsWith "more games decide.") &&
  ((Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).issue? "lead" (20/100)).any (·.endsWith "It is clearly less.")
#guard ((Gap.apart ⟨3180,6000⟩ ⟨2640,6000⟩).issue? "lead" 0 (some (5/100))).any (·.endsWith "It is clearly too great.")
#guard ((Gap.apart ⟨127,240⟩ ⟨106,240⟩).needs [0]).any fun n => (Gap.apart ⟨n*127/240+1,n⟩ ⟨n*106/240,n⟩).above &&
  !(Gap.apart ⟨n*9/10*127/240,n*9/10⟩ ⟨n*9/10*106/240,n*9/10⟩).above

/-! Wrong answers. A game with a true chance of one half gives few clear verdicts, and a comparison without noise gives many. -/
def coin (chance seed : Nat) : Bool := ((Dice.ofSeed seed).roll 100).1 < chance
def samples : List Wins := (List.range 400).map fun k => ⟨(List.range 100).countP fun i => coin 50 (100*k+i),100⟩
#guard samples.countP (·.above (1/2)) ≤ 8 && samples.countP (·.below (1/2)) ≤ 8 && 100 ≤ samples.countP fun w => 1/2 < w.rate
#guard ((samples.zip (samples.drop 1)).countP fun (a,b) => (Gap.apart a b).above) ≤ 8 && samples.all (!·.between (45/100) (55/100))

/-! A clear verdict in the build, with an early end. A coin with 60 of 100 is above one half in 1000 games, and not in 20. A fair coin never is. -/
#guard Lab.verdicts [.clearly 1000 (coin 60) (·.above (1/2)),.clearly 20 (fun k => coin 60 (5000+k)) (·.above (1/2)),.clearly 1000 (coin 50) (·.above (1/2)),
    .clearly 1000 (coin 60) (·.between (1/2) (7/10))] 50
  == [true,false,false,true]
#guard (Claim.clearly 4 (fun _ => true) (·.above (1/2))).answer == some false
example : (Claim.clearly 0 (coin 60) (·.above (1/2))).verdict = false := by rw [Claim.clearly_eq]; decide +kernel

/-! Stored trials. The setup of this small game is the chance to win. -/
def rows : List (Stored Nat) := [⟨"even",50,0,3000,1520,1956171414265⟩,⟨"good",60,5000,3000,1776,1982525727263⟩]
#guard StoredTrials.measure rows coin == rows.map fun r => (r.name,r.won,r.head)
def trials : StoredTrials Nat := {rows,mark := "a"}
#guard trials.issues "a" coin == [] && trials.issues "a" coin 1 == []
#guard trials.issues "b" coin == ["The design has the mark b, and the trials have a. Play the trials again."]
-- A changed rule with the old mark: the replay finds it. Impossible counts, two equal names and a build without a game fail too.
#guard (trials.issues "a" fun c s => coin (c+30) s).length == 2
#guard ({trials with rows := [⟨"even",50,0,10,11,5⟩]} : StoredTrials Nat).issues "a" coin == ["even: the counts are impossible."]
#guard ({trials with rows := rows ++ rows.take 1} : StoredTrials Nat).issues "a" coin == ["even: two trials have this name."]
#guard ({trials with look := 0} : StoredTrials Nat).issues "a" coin != [] && StoredTrials.setups rows == [("even",50,0,3000),("good",60,5000,3000)]
def lead : List Wins → Bool | [a,b] => (Gap.apart a b).above (4/100) | _ => false
#guard trials.holds ["good","even"] lead && !trials.holds ["even","good"] lead && !trials.holds ["good","evn"] lead && !trials.holds ["good","evn"] fun _ => true

/-! The head holds the answer of each game. A count of the won games passes with a changed rule that wins other games. -/
#guard answers [] == 1 && answers [true,false,true] == 13 && answers [false,true,true] != answers [true,true,false] && 3 < answers [false,false,false]
/-- The same coin with its sides in another order, so other games are won. -/
def turned (chance seed : Nat) : Bool := 100-chance ≤ ((Dice.ofSeed seed).roll 100).1
def countsOnly : StoredTrials Nat := {trials with rows := [⟨"even",50,0,3000,1520,26⟩,⟨"good",60,5000,3000,1776,25⟩]}
-- Old trials with a count still pass, and `counted` gives the number that must take its place.
#guard countsOnly.issues "a" coin == [] && trials.counted coin == []
#guard countsOnly.counted coin == ["even: the head 26 is only a count. Store 1956171414265.","good: the head 25 is only a count. Store 1982525727263."]
#guard (countsOnly.counted turned).any (·.endsWith "Play the trial again.")
/-- A changed rule with the same number of won games among the first two. -/
def second (first : Bool) (_ seed : Nat) : Bool := seed%2 == (if first then 0 else 1)
#guard ({rows := [⟨"half",0,0,100,50,1⟩],mark := "a",look := 2} : StoredTrials Nat).issues "a" (second false) == []
#guard ({rows := [⟨"half",0,0,100,50,answers [true,false]⟩],mark := "a",look := 2} : StoredTrials Nat).issues "a" (second true) == []
#guard ({rows := [⟨"half",0,0,100,50,answers [true,false]⟩],mark := "a",look := 2} : StoredTrials Nat).issues "a" (second false) ==
  ["half: the first 2 games give 1 won with the answers 5, and the trial had 1 won with the answers 6. Play the trial again."]
-- The first 40 games cannot lose more games than all games do, or win more of them.
#guard [(38,20),(5,20),(1,answers (.replicate 40 true)),(41,20)].all fun (won,head) =>
  ({trials with rows := [⟨"even",50,0,41,won,head⟩]} : StoredTrials Nat).issues "a" coin == ["even: the counts are impossible."]
-- No name is no evidence.
#guard !trials.holds [] fun _ => true

/-! Means. The number of a game is a roll from 0 to 9 with a bonus, so the true mean is 4.5 and the bonus. -/
def roll (bonus seed : Nat) : Rat := (((Dice.ofSeed seed).roll 10).1+bonus : Nat)
def rolls (bonus first n : Nat) : List Rat := (List.range n).map fun k => roll bonus (first+k)
def nine (l : List Rat) : Mean := .of l (some 9)
#guard Mean.of [1,2,6] == {games := 3,sum := 9,squares := 41} && (Mean.of [1,2,6]).value == 3 && (Mean.of [1,2,6]).noise.floor == 2 && (default : Mean).value == 0
-- A lucky small sample: the mean of a sample is above 5, and the true mean is not. The verdict is never clear, and a naive comparison passes.
def lucky : Option Mean := ((List.range 100).map fun k => nine (rolls 0 (40*k) 40)).find? fun m => 5 < m.value
#guard lucky.any fun m => !m.above 5 && !m.below 5 && (m.issue? "roll" (some 5)).any (·.endsWith "more games decide.")
#guard let m := nine (rolls 0 0 3000); m.below 5 && m.between 4 5 && !m.above 4.5 && (nine (rolls 1 0 3000)).above 5
-- Equal numbers in a few games show nothing, because a rare great value can be missing.
#guard !(Mean.of (.replicate 29 2) (some 1)).below 3 && (Mean.of (.replicate 30 2) (some 1)).below 3 && !(Mean.of (.replicate 30 2) (some 10)).below 3 && !(default : Mean).above (-1)
-- One game in 20 costs 10 points, so the mean is a half. Many samples of 30 games have no such game, and none of them shows a mean below 0.1. The old rule took the 30 zeros as an exact result.
def rare (seed : Nat) : Rat := if ((Dice.ofSeed seed).roll 20).1 = 0 then 10 else 0
def rares (range : Option Rat) (n : Nat) : List Mean := (List.range 200).map fun k => .of ((List.range n).map fun i => rare (n*k+i)) range
#guard 30 ≤ (rares none 30).countP (·.sum == 0) && (rares (some 10) 30).all (!·.below (1/10)) &&
  (rares (some 10) 100).countP (·.below (1/2)) ≤ 3 && (rares (some 10) 100).countP (·.above (1/2)) ≤ 3
#guard (Mean.of (.replicate 500 0) (some 10)).below (1/10)
-- Without the range of the numbers no verdict is clear, and a range that the numbers break is none.
#guard ((Mean.of (.replicate 400 0)).issue? "cost" none (some 1)).any (·.endsWith "Without it, a rare great number can be missing.")
#guard ((Mean.of ((List.range 40).map fun k => (10*(k%2) : Nat)) (some 3)).issue? "cost" none (some 9)).any (·.endsWith "The range is too small for these numbers.")
-- The number that `needs` gives is enough.
#guard ((nine (rolls 0 0 100)).needs [9/2]).any fun n => let m := nine (rolls 0 0 100); let c : Rat := (n+3 : Nat)/(100 : Rat)
  (Mean.mk (n+3) (m.sum*c) (m.squares*c) m.range).level.clear (9/2) && !(Mean.mk (n*6/10) (m.sum*(n*6/10 : Nat)/100) (m.squares*(n*6/10 : Nat)/100) m.range).level.clear (9/2)
#guard (Mean.of (.replicate 30 2) (some 1)).issue? "deaths" none (some 3) == none && ((Mean.of (.replicate 30 2) (some 1)).issue? "deaths" (some 3)).any (·.endsWith "It is clearly less.")
#guard (Mean.of (.replicate 40 (7/2)) (some 1)).issue? "deaths" (some 1) (some 3) == some "deaths: the mean is 3.50 after 40 games. It must be greater than 1.00 and less than 3.00. It is clearly \
    too great."
#guard ((Mean.of [4,4] (some 1)).issue? "deaths" none (some 5)).any (·.endsWith "Fewer than 30 games decide nothing.") && decimal (-41/20) == "-2.05"

/-! Two means. One more point is luck in 40 games and clear in 1000. On the same seeds the dice cancel, and then 40 games are enough. The range 1 is right only for this pair: the bonus is the whole
difference. -/
#guard !(Mean.apart (nine (rolls 1 0 40)) (nine (rolls 0 9000 40))).above && (Mean.apart (nine (rolls 1 0 1000)) (nine (rolls 0 9000 1000))).between (1/2) (3/2)
#guard (Mean.paired (rolls 1 0 40) (rolls 0 0 40) (some 1)).above (1/2) && !(Mean.paired (rolls 1 0 40) (rolls 0 0 40)).above && !(Mean.apart (nine (rolls 1 0 40)) (nine (rolls 0 0 40))).above (1/2)
#guard !(Mean.paired (rolls
    1 0 40) (rolls 0 0 41) (some 1)).above (-9) && !(Mean.paired (rolls 1 0 20) (rolls 0 0 20) (some 1)).above && !(Mean.apart (nine (rolls 9 0 1000)) (nine (rolls 0 0 9))).above
#guard ((Mean.apart (nine (rolls 0 0 1000)) (nine (rolls 1 9000 1000))).issue? "bonus" (text := decimal)).any fun s => (s.splitOn "the difference is -").length == 2 && s.endsWith "It is \
    clearly less."
-- Two samples of the same game seldom give a clear difference.
#guard ((List.range 200).countP fun k => let m (i : Nat) := nine (rolls 0 (100*(2*k+i)) 100); (Mean.apart (m 0) (m 1)).above) ≤ 5

/-! Stored means. -/
def sums : List (StoredMean Nat) := [⟨"plain",0,0,3000,13287,83171,10593232724986764199,some 9⟩,⟨"bonus",2,5000,3000,19642,154152,3079714856682355126,some 9⟩]
#guard StoredMeans.measure sums roll == sums.map fun r => (r.name,r.sum,r.squares,r.head)
def means : StoredMeans Nat := {rows := sums,mark := "a"}
#guard means.issues "a" roll == [] && means.issues "a" roll 1 == [] && means.issues "b" roll == ["The design has the mark b, and the trials have a. Play the trials again."]
#guard (means.issues "a" fun b s => roll (b+1) s).length == 2 && ({means with look := 0} : StoredMeans Nat).issues "a" roll != []
#guard ({means with rows := [⟨"plain",0,0,3000,13500,100,0,none⟩]} : StoredMeans Nat).issues "a" roll == ["plain: the counts are impossible."]
#guard ({means with rows := sums ++ sums.take 1} : StoredMeans Nat).issues "a" roll == ["plain: two trials have this name."]
-- A trial with fewer games than the replay plays all of them, and its sums must be the ones of the replay.
def short : StoredMean Nat := let l := rolls 0 0 10; ⟨"short",0,0,10,l.sum,(Mean.of l).squares,digest l,some 9⟩
#guard ({means with rows := [short]} : StoredMeans Nat).issues "a" roll == [] && ({means with rows := [{short with head := 1}]} : StoredMeans Nat).issues "a" roll != [] &&
  ({means with rows := [{short with sum := short.sum+1}]} : StoredMeans Nat).issues "a" roll == ["short: the counts are impossible."]
-- The same numbers in another order have the same sum, and the replay finds them.
#guard digest [1,2] != digest [2,1] && ({means with rows := [short]} : StoredMeans Nat).issues "a" (fun b s => roll b (9-s)) != [] && !means.holds [] fun _ => true
def richer : List Mean → Bool | [a,b] => (Mean.apart a b).above (3/2) | _ => false
#guard means.holds ["bonus","plain"] richer && !means.holds ["plain","bonus"] richer && !means.holds ["bonus","plan"] fun _ => true
end GamelibTest.BalanceStored
